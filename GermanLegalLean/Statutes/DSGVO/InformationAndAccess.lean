import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.DSGVO.InformationAndAccess

open BGB

abbrev transparentSource := "dsgvo.art12.1.transparent-form"
abbrev oneMonthSource := "dsgvo.art12.3.one-month-deadline"
abbrev extensionSource := "dsgvo.art12.3.extension-two-months"
abbrev extensionNoticeSource := "dsgvo.art12.3.extension-notice-within-one-month"
abbrev noActionSource := "dsgvo.art12.4.no-action-reasons-within-one-month"
abbrev feeSource := "dsgvo.art12.5.a-fee-for-manifestly-unfounded-or-excessive"
abbrev refusalSource := "dsgvo.art12.5.b-refusal-for-manifestly-unfounded-or-excessive"
abbrev collectionIntroSource := "dsgvo.art13.1.collection-intro"
abbrev controllerIdentitySource := "dsgvo.art13.1.a-controller-identity"
abbrev purposes13Source := "dsgvo.art13.1.c-purposes-and-legal-basis"
abbrev legitimateInterestsSource := "dsgvo.art13.1.d-legitimate-interests"
abbrev rights13Source := "dsgvo.art13.2.b-existence-of-rights"
abbrev withdrawal13Source := "dsgvo.art13.2.c-withdrawal-right"
abbrev complaint13Source := "dsgvo.art13.2.d-complaint-right"
abbrev categories14Source := "dsgvo.art14.1.d-categories-of-data"
abbrev source14Source := "dsgvo.art14.2.f-source-of-data"
abbrev withinMonth14Source := "dsgvo.art14.3.a-information-within-one-month"
abbrev accessIntroSource := "dsgvo.art15.1.confirmation-and-access"
abbrev purposes15Source := "dsgvo.art15.1.a-purposes"
abbrev categories15Source := "dsgvo.art15.1.b-categories-of-data"
abbrev recipients15Source := "dsgvo.art15.1.c-recipients"
abbrev duration15Source := "dsgvo.art15.1.d-storage-duration"
abbrev rights15Source := "dsgvo.art15.1.e-rights-of-data-subject"
abbrev complaint15Source := "dsgvo.art15.1.f-complaint-right"
abbrev source15Source := "dsgvo.art15.1.g-source-if-not-collected-from-subject"

/-- Fristmodell dieses Pakets (Vereinfachung, kein Kalenderrecht):
    ein Monat = 30 Ticks, die Verlängerung um zwei Monate höchstens
    weitere 60 Ticks, insgesamt höchstens 90 Ticks. -/
structure Request where
  subject : String
  receivedAt : Tick
  answeredAt : Tick
  extensionNotifiedAt : Option Tick := none
  complexOrNumerous : Evidence := .no
  manifestlyUnfoundedOrExcessive : Evidence := .no
  feeCharged : Bool := false
  refused : Bool := false
  deriving Repr

def Request.answeredWithinOneMonth (r : Request) : Guard :=
  .check "Antwort innerhalb eines Monats nach Eingang des Antrags (Art. 12 Abs. 3 Satz 1; 30 Ticks)"
    (r.answeredAt ≤ r.receivedAt + 30)

def Request.extensionLawful (r : Request) : Guard := .all [
  .check "Antwort innerhalb der um zwei Monate verlängerten Frist (Art. 12 Abs. 3 Satz 2; insgesamt 90 Ticks)"
    (r.answeredAt ≤ r.receivedAt + 90),
  .check "Fristverlängerung innerhalb eines Monats mitgeteilt (Art. 12 Abs. 3 Satz 3; 30 Ticks)"
    (match r.extensionNotifiedAt with
     | some t => t ≤ r.receivedAt + 30
     | none => false),
  .fact "Verlängerung wegen Komplexität oder Vielzahl von Anträgen erforderlich (Art. 12 Abs. 3 Satz 2)"
    r.complexOrNumerous [extensionSource]]

def Request.feeOrRefusalJustified (r : Request) : Guard := .all [
  .fact "Offenkundig unbegründet oder exzessiv, insbesondere bei häufiger Wiederholung (Art. 12 Abs. 5 lit. a und b)"
    r.manifestlyUnfoundedOrExcessive [feeSource, refusalSource],
  .check "Entgelt wird verlangt oder die Tätigkeit wird verweigert (Art. 12 Abs. 5 lit. a und b)"
    (r.feeCharged || r.refused)]

structure TransparentForm where
  preciseTransparentUnderstandableAccessible : Evidence := .yes
  clearSimpleLanguage : Evidence := .yes
  especiallyForChildren : Bool := false
  childAppropriate : Evidence := .yes
  deriving Repr

def TransparentForm.transparentForm (f : TransparentForm) : Guard := .all [
  .fact "Präzise, transparente, verständliche und leicht zugängliche Form (Art. 12 Abs. 1)"
    f.preciseTransparentUnderstandableAccessible [transparentSource],
  .fact "Klare und einfache Sprache (Art. 12 Abs. 1)" f.clearSimpleLanguage [transparentSource],
  .any [.check "Information richtet sich nicht speziell an Kinder" (!f.especiallyForChildren),
        .fact "Information ist für Kinder besonders verständlich (Art. 12 Abs. 1)"
          f.childAppropriate [transparentSource]]]

structure Notice13 where
  collectedFromSubject : Evidence := .yes
  controllerIdentityGiven : Evidence := .yes
  purposesAndLegalBasisGiven : Evidence := .yes
  legitimateInterestsGiven : Evidence := .yes
  basedOnLegitimateInterests : Bool := false
  rightsExistenceGiven : Evidence := .yes
  withdrawalRightGiven : Evidence := .yes
  basedOnConsent : Bool := false
  complaintRightGiven : Evidence := .yes
  deriving Repr

def Notice13.notice13Complete (n : Notice13) : Guard := .all [
  .fact "Mitteilung zum Zeitpunkt der Erhebung bei der betroffenen Person (Art. 13 Abs. 1)"
    n.collectedFromSubject [collectionIntroSource],
  .fact "Name und Kontaktdaten des Verantwortlichen (Art. 13 Abs. 1 lit. a)"
    n.controllerIdentityGiven [controllerIdentitySource],
  .fact "Zwecke und Rechtsgrundlage (Art. 13 Abs. 1 lit. c)"
    n.purposesAndLegalBasisGiven [purposes13Source],
  .any [.check "Verarbeitung beruht nicht auf Artikel 6 Absatz 1 Buchstabe f" (!n.basedOnLegitimateInterests),
        .fact "Berechtigte Interessen mitgeteilt (Art. 13 Abs. 1 lit. d)"
          n.legitimateInterestsGiven [legitimateInterestsSource]],
  .fact "Bestehen des Rechts auf Auskunft, Berichtigung, Löschung, Einschränkung, Widerspruch und Datenübertragbarkeit (Art. 13 Abs. 2 lit. b)"
    n.rightsExistenceGiven [rights13Source],
  .any [.check "Verarbeitung beruht nicht auf Einwilligung nach Artikel 6 Absatz 1 Buchstabe a oder Artikel 9 Absatz 2 Buchstabe a" (!n.basedOnConsent),
        .fact "Recht auf jederzeitigen Widerruf der Einwilligung mitgeteilt (Art. 13 Abs. 2 lit. c)"
          n.withdrawalRightGiven [withdrawal13Source]],
  .fact "Bestehen eines Beschwerderechts bei einer Aufsichtsbehörde (Art. 13 Abs. 2 lit. d)"
    n.complaintRightGiven [complaint13Source]]

structure Notice14 where
  obtainedAt : Tick := 0
  providedAt : Tick := 0
  categoriesGiven : Evidence := .yes
  sourceGiven : Evidence := .yes
  alreadyInformed : Evidence := .no
  deriving Repr

def Notice14.notice14Complete (n : Notice14) : Guard := .all [
  .fact "Kategorien personenbezogener Daten mitgeteilt (Art. 14 Abs. 1 lit. d)"
    n.categoriesGiven [categories14Source],
  .fact "Quelle der personenbezogenen Daten mitgeteilt (Art. 14 Abs. 2 lit. f)"
    n.sourceGiven [source14Source],
  .check "Information längstens innerhalb eines Monats nach Erlangung (Art. 14 Abs. 3 lit. a; 30 Ticks)"
    (n.providedAt ≤ n.obtainedAt + 30)]

structure Access15 where
  confirmationAndAccessGiven : Evidence := .yes
  purposesGiven : Evidence := .yes
  categoriesGiven : Evidence := .yes
  recipientsGiven : Evidence := .yes
  storageDurationGiven : Evidence := .yes
  rightsGiven : Evidence := .yes
  complaintGiven : Evidence := .yes
  sourceGiven : Evidence := .yes
  collectedFromSubject : Bool := true
  automatedDecisionInfoGiven : Evidence := .yes
  furtherCopyFeeCharged : Bool := false
  deriving Repr

def Access15.accessCatalogueComplete (a : Access15) : Guard := .all [
  .fact "Bestätigung und Auskunft über die personenbezogenen Daten (Art. 15 Abs. 1)"
    a.confirmationAndAccessGiven [accessIntroSource],
  .fact "Verarbeitungszwecke mitgeteilt (Art. 15 Abs. 1 lit. a)" a.purposesGiven [purposes15Source],
  .fact "Kategorien personenbezogener Daten mitgeteilt (Art. 15 Abs. 1 lit. b)"
    a.categoriesGiven [categories15Source],
  .fact "Empfänger oder Kategorien von Empfängern mitgeteilt (Art. 15 Abs. 1 lit. c)"
    a.recipientsGiven [recipients15Source],
  .fact "Geplante Speicherdauer oder Kriterien für ihre Festlegung mitgeteilt (Art. 15 Abs. 1 lit. d)"
    a.storageDurationGiven [duration15Source],
  .fact "Rechte auf Berichtigung, Löschung, Einschränkung und Widerspruch mitgeteilt (Art. 15 Abs. 1 lit. e)"
    a.rightsGiven [rights15Source],
  .fact "Bestehen eines Beschwerderechts bei einer Aufsichtsbehörde (Art. 15 Abs. 1 lit. f)"
    a.complaintGiven [complaint15Source],
  .any [.check "Daten wurden bei der betroffenen Person erhoben" a.collectedFromSubject,
        .fact "Alle verfügbaren Informationen über die Herkunft der Daten mitgeteilt (Art. 15 Abs. 1 lit. g)"
          a.sourceGiven [source15Source]]]

structure InactionNotice where
  reasonsGiven : Evidence := .yes
  complaintAndRemedyInfoGiven : Evidence := .yes
  notifiedAt : Tick := 0
  deriving Repr

def inactionNoticeLawful (r : Request) (n : InactionNotice) : Guard := .all [
  .check "Verantwortlicher wird auf den Antrag hin nicht tätig" r.refused,
  .fact "Gründe für das Nichtstun mitgeteilt (Art. 12 Abs. 4)" n.reasonsGiven [noActionSource],
  .fact "Möglichkeit, Beschwerde einzulegen oder einen gerichtlichen Rechtsbehelf einzulegen, mitgeteilt (Art. 12 Abs. 4)"
    n.complaintAndRemedyInfoGiven [noActionSource],
  .check "Unterrichtung ohne Verzögerung, spätestens innerhalb eines Monats (Art. 12 Abs. 4; 30 Ticks)"
    (n.notifiedAt ≤ r.receivedAt + 30)]

structure Matter where
  request : Request
  form : TransparentForm := {}
  notice13 : Notice13 := {}
  notice14 : Notice14 := { obtainedAt := 0, providedAt := 10 }
  access15 : Access15 := {}
  inaction : InactionNotice := { notifiedAt := 10 }
  deriving Repr

def Matter.findings (m : Matter) : List (Branch String) :=
  [⟨"art12-1-transparent-form", [transparentSource], m.request.subject,
     "Information in präziser, transparenter, verständlicher und leicht zugänglicher Form in klarer und einfacher Sprache (Art. 12 Abs. 1)",
     m.form.transparentForm, none⟩,
   ⟨"art12-3-one-month", [oneMonthSource], m.request.subject,
     "Information über die ergriffenen Maßnahmen innerhalb eines Monats nach Eingang des Antrags (Art. 12 Abs. 3 Satz 1; 30 Ticks)",
     m.request.answeredWithinOneMonth, some m.request.answeredAt⟩,
   ⟨"art12-3-extension", [extensionSource, extensionNoticeSource], m.request.subject,
     "Frist um zwei Monate verlängert und Verlängerung innerhalb eines Monats mit Gründen mitgeteilt (Art. 12 Abs. 3 Sätze 2 und 3; insgesamt 90 Ticks)",
     m.request.extensionLawful, some m.request.answeredAt⟩,
   ⟨"art12-4-no-action", [noActionSource], m.request.subject,
     "Bei Nichtstun Gründe und Rechtsbehelfsmöglichkeiten spätestens innerhalb eines Monats mitgeteilt (Art. 12 Abs. 4; 30 Ticks)",
     inactionNoticeLawful m.request m.inaction, some m.inaction.notifiedAt⟩,
   ⟨"art12-5-fee-or-refusal", [feeSource, refusalSource], m.request.subject,
     if m.request.feeCharged then
       "Angemessenes Entgelt bei offenkundig unbegründetem oder exzessivem Antrag (Art. 12 Abs. 5 lit. a)"
     else if m.request.refused then
       "Verweigerung der Tätigkeit bei offenkundig unbegründetem oder exzessivem Antrag (Art. 12 Abs. 5 lit. b)"
     else
       "Entgelt oder Verweigerung bei offenkundig unbegründetem oder exzessivem Antrag (Art. 12 Abs. 5 lit. a und b)",
     m.request.feeOrRefusalJustified, none⟩,
   ⟨"art13-notice-complete", [collectionIntroSource, controllerIdentitySource, purposes13Source,
      legitimateInterestsSource, rights13Source, withdrawal13Source, complaint13Source], m.request.subject,
     "Vollständige Information bei Erhebung, einschließlich Zwecke und Rechtsgrundlage, bedingter berechtigter Interessen und Widerrufsbelehrung sowie Beschwerderecht (Art. 13)",
     m.notice13.notice13Complete, none⟩,
   ⟨"art14-notice-complete", [categories14Source, source14Source, withinMonth14Source], m.request.subject,
     "Information bei nicht bei der betroffenen Person erhobenen Daten mit Kategorien und Herkunft längstens innerhalb eines Monats (Art. 14 Abs. 1 lit. d, Abs. 2 lit. f, Abs. 3 lit. a; 30 Ticks)",
     m.notice14.notice14Complete, some m.notice14.providedAt⟩,
   ⟨"art15-access-catalogue", [accessIntroSource, purposes15Source, categories15Source, recipients15Source,
      duration15Source, rights15Source, complaint15Source, source15Source], m.request.subject,
     "Bestätigung und Auskunft mit dem Katalog des Art. 15 Abs. 1 lit. a bis g, soweit die Herkunftsangabe nach der Erhebungsart erforderlich ist",
     m.access15.accessCatalogueComplete, none⟩]

namespace Examples

def timelyResponse : Matter := {
  request := { subject := "Betroffene Person A", receivedAt := 0, answeredAt := 20 },
  form := {},
  notice13 := {},
  notice14 := { obtainedAt := 0, providedAt := 10 },
  access15 := {},
  inaction := { notifiedAt := 10 } }

def lateResponse : Matter :=
  { timelyResponse with request := { timelyResponse.request with answeredAt := 31 } }

def lawfulExtension : Matter :=
  { timelyResponse with request := { timelyResponse.request with
      answeredAt := 90, extensionNotifiedAt := some 20, complexOrNumerous := .yes } }

def lateExtensionNotice : Matter :=
  { timelyResponse with request := { timelyResponse.request with
      answeredAt := 80, extensionNotifiedAt := some 31, complexOrNumerous := .yes } }

def tooLateExtensionAnswer : Matter :=
  { timelyResponse with request := { timelyResponse.request with
      answeredAt := 95, extensionNotifiedAt := some 20, complexOrNumerous := .yes } }

def excessiveFee : Matter :=
  { timelyResponse with request := { timelyResponse.request with
      manifestlyUnfoundedOrExcessive := .yes, feeCharged := true } }

def excessiveRefusal : Matter :=
  { timelyResponse with
      request := { timelyResponse.request with
        manifestlyUnfoundedOrExcessive := .yes, refused := true },
      inaction := { timelyResponse.inaction with notifiedAt := 40 } }

def noActionNotice : Matter :=
  { timelyResponse with
      request := { timelyResponse.request with refused := true },
      inaction := { timelyResponse.inaction with notifiedAt := 25 } }

def collectionComplete : Matter :=
  { timelyResponse with notice13 := { timelyResponse.notice13 with
      basedOnLegitimateInterests := true, basedOnConsent := true } }

def collectionIncompletePurposes : Matter :=
  { timelyResponse with notice13 := { timelyResponse.notice13 with
      purposesAndLegalBasisGiven := .no } }

def thirdPartyNotice : Matter :=
  { timelyResponse with
      notice14 := { timelyResponse.notice14 with providedAt := 25 },
      access15 := { timelyResponse.access15 with collectedFromSubject := false } }

def thirdPartyLate : Matter :=
  { timelyResponse with
      notice14 := { timelyResponse.notice14 with providedAt := 45 },
      access15 := { timelyResponse.access15 with collectedFromSubject := false } }

def accessComplete : Matter :=
  { timelyResponse with access15 := { timelyResponse.access15 with collectedFromSubject := false } }

def accessIncomplete : Matter :=
  { timelyResponse with access15 := { timelyResponse.access15 with
      collectedFromSubject := false, recipientsGiven := .no } }

def childTransparent : Matter :=
  { timelyResponse with form := { timelyResponse.form with especiallyForChildren := true } }

def childTransparentInappropriate : Matter :=
  { timelyResponse with form := { timelyResponse.form with
      especiallyForChildren := true, childAppropriate := .no } }

theorem answered_within_one_month_boundary :
    ({ subject := "P", receivedAt := 0, answeredAt := 30 } : Request).answeredWithinOneMonth.established ∧
    ({ subject := "P", receivedAt := 0, answeredAt := 31 } : Request).answeredWithinOneMonth.established false := by
  decide

theorem lawful_extension_up_to_ninety_ticks :
    ({ subject := "P", receivedAt := 0, answeredAt := 90, extensionNotifiedAt := some 20,
        complexOrNumerous := .yes } : Request).extensionLawful.established ∧
    ({ subject := "P", receivedAt := 0, answeredAt := 95, extensionNotifiedAt := some 20,
        complexOrNumerous := .yes } : Request).extensionLawful.established false ∧
    ({ subject := "P", receivedAt := 0, answeredAt := 90, extensionNotifiedAt := some 31,
        complexOrNumerous := .yes } : Request).extensionLawful.established false ∧
    ({ subject := "P", receivedAt := 0, answeredAt := 90, extensionNotifiedAt := none,
        complexOrNumerous := .yes } : Request).extensionLawful.established false ∧
    ({ subject := "P", receivedAt := 0, answeredAt := 90, extensionNotifiedAt := some 20,
        complexOrNumerous := .no } : Request).extensionLawful.established false := by
  decide

theorem excessive_fee_or_refusal_requires_manifest_excess :
    ({ subject := "P", receivedAt := 0, answeredAt := 20,
        manifestlyUnfoundedOrExcessive := .yes, feeCharged := true } : Request).feeOrRefusalJustified.established ∧
    ({ subject := "P", receivedAt := 0, answeredAt := 20,
        manifestlyUnfoundedOrExcessive := .yes, refused := true } : Request).feeOrRefusalJustified.established ∧
    ({ subject := "P", receivedAt := 0, answeredAt := 20,
        manifestlyUnfoundedOrExcessive := .no, feeCharged := true } : Request).feeOrRefusalJustified.established false ∧
    ({ subject := "P", receivedAt := 0, answeredAt := 20,
        manifestlyUnfoundedOrExcessive := .yes } : Request).feeOrRefusalJustified.established false := by
  decide

theorem transparent_form_for_children :
    ({ especiallyForChildren := true, childAppropriate := .yes } : TransparentForm).transparentForm.established ∧
    ({ especiallyForChildren := true, childAppropriate := .no } : TransparentForm).transparentForm.established false ∧
    ({ especiallyForChildren := false, childAppropriate := .no } : TransparentForm).transparentForm.established := by
  decide

theorem collection_notice_requires_purposes_and_conditional_items :
    ({} : Notice13).notice13Complete.established ∧
    ({ basedOnLegitimateInterests := true, basedOnConsent := true } : Notice13).notice13Complete.established ∧
    ({ purposesAndLegalBasisGiven := .no } : Notice13).notice13Complete.established false ∧
    ({ basedOnLegitimateInterests := true, legitimateInterestsGiven := .no } : Notice13).notice13Complete.established false ∧
    ({ basedOnConsent := true, withdrawalRightGiven := .no } : Notice13).notice13Complete.established false ∧
    ({ basedOnLegitimateInterests := false, legitimateInterestsGiven := .no,
        basedOnConsent := false, withdrawalRightGiven := .no } : Notice13).notice13Complete.established := by
  decide

theorem third_party_notice_within_one_month :
    ({ obtainedAt := 0, providedAt := 30 } : Notice14).notice14Complete.established ∧
    ({ obtainedAt := 0, providedAt := 31 } : Notice14).notice14Complete.established false ∧
    ({ obtainedAt := 0, providedAt := 10, sourceGiven := .no } : Notice14).notice14Complete.established false ∧
    ({ obtainedAt := 0, providedAt := 10, categoriesGiven := .no } : Notice14).notice14Complete.established false := by
  decide

theorem access_catalogue_complete_and_conditional_source :
    ({ collectedFromSubject := false, sourceGiven := .yes } : Access15).accessCatalogueComplete.established ∧
    ({ collectedFromSubject := false, sourceGiven := .no } : Access15).accessCatalogueComplete.established false ∧
    ({ collectedFromSubject := true, sourceGiven := .no } : Access15).accessCatalogueComplete.established ∧
    ({ collectedFromSubject := false, recipientsGiven := .no } : Access15).accessCatalogueComplete.established false := by
  decide

theorem no_action_notice_within_one_month :
    (inactionNoticeLawful ({ subject := "P", receivedAt := 0, answeredAt := 20, refused := true } : Request)
      ({ notifiedAt := 30 } : InactionNotice)).established ∧
    (inactionNoticeLawful ({ subject := "P", receivedAt := 0, answeredAt := 20, refused := true } : Request)
      ({ notifiedAt := 31 } : InactionNotice)).established false ∧
    (inactionNoticeLawful ({ subject := "P", receivedAt := 0, answeredAt := 20, refused := true } : Request)
      ({ notifiedAt := 10, reasonsGiven := .no } : InactionNotice)).established false := by
  decide

private def demo (id description : String) (m : Matter) : PackageCase :=
  ⟨"information-access-" ++ id, description, m.findings, none, [],
    ["Fristmodell als Vereinfachung: ein Monat = 30 Ticks, eine Verlängerung um zwei Monate höchstens weitere 60 Ticks bis insgesamt 90 Ticks; kein Kalenderrecht und keine Berechnung konkreter Kalender-, Wochenend- oder Feiertagsfristen.",
     "Die Evidence-Felder sind festgestellte Eingaben; die Vollständigkeit der Kataloge wird nur an den modellierten Feldern geprüft, nicht an einer inhaltlichen Prüfung der erteilten Informationen."]⟩

def cases : List PackageCase := [
  demo "timely-response"
    "Fristgerechte Antwort nach 20 Ticks in transparenter Form." timelyResponse,
  demo "one-month-exceeded"
    "Antwort erst nach 31 Ticks ohne Verlängerung." lateResponse,
  demo "lawful-extension"
    "Komplexer Antrag, Verlängerung am Tick 20 mitgeteilt, Antwort am Tick 90." lawfulExtension,
  demo "late-extension-notice"
    "Verlängerungsmitteilung erst am Tick 31." lateExtensionNotice,
  demo "extension-answer-too-late"
    "Antwort am Tick 95 trotz rechtzeitiger Verlängerungsmitteilung." tooLateExtensionAnswer,
  demo "excessive-fee"
    "Häufig wiederholter exzessiver Antrag, angemessenes Entgelt wird verlangt." excessiveFee,
  demo "excessive-refusal"
    "Exzessiver Antrag wird verweigert, die Nichtstun-Unterrichtung erfolgt erst am Tick 40." excessiveRefusal,
  demo "no-action-notice"
    "Verantwortlicher wird nicht tätig und begründet dies am Tick 25." noActionNotice,
  demo "collection-notice-complete"
    "Information bei Erhebung mit berechtigten Interessen und Widerrufsbelehrung auf den jeweils einschlägigen Grundlagen." collectionComplete,
  demo "collection-notice-incomplete-purposes"
    "Information bei Erhebung ohne mitgeteilte Zwecke und Rechtsgrundlage." collectionIncompletePurposes,
  demo "third-party-notice"
    "Nicht bei der betroffenen Person erhobene Daten, Kategorien und Herkunft innerhalb von 25 Ticks mitgeteilt." thirdPartyNotice,
  demo "third-party-late"
    "Information bei nicht bei der betroffenen Person erhobenen Daten erst nach 45 Ticks." thirdPartyLate,
  demo "access-complete"
    "Vollständiger Auskunftskatalog einschließlich Herkunft, weil die Daten nicht bei der betroffenen Person erhoben wurden." accessComplete,
  demo "access-incomplete"
    "Auskunftskatalog ohne mitgeteilte Empfänger oder Empfängerkategorien." accessIncomplete,
  demo "transparent-child-form"
    "Speziell an Kinder gerichtete Information in kindgerechter Sprache." childTransparent,
  demo "transparent-child-form-not-appropriate"
    "Speziell an Kinder gerichtete Information, die nicht kindgerecht gestaltet ist." childTransparentInappropriate
]

end Examples

def package : Package := ⟨"information-access", "Transparente Kommunikation und Fristen nach Art. 12, Informationspflichten nach Art. 13 und 14 und Auskunftsrecht nach Art. 15 DSGVO", Examples.cases⟩

end GermanLegalLean.DSGVO.InformationAndAccess
