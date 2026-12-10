import GermanLegalLean.Statutes.HGB.CommercialBusiness

namespace GermanLegalLean.HGB.RegisteredMerchant

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment Observation)
open CommercialBusiness (Business)

abbrev entrySource := "hgb.2.1.optional-entry-constitutes-commercial-business"
abbrev optionSource := "hgb.2.2.registration-is-a-right-without-duty"
abbrev deletionSource := "hgb.2.3.deletion-available-on-application-while-section-1-condition-absent"

structure Entry where
  business : Business
  firm : String
  registerId : String
  entered : Observation
  deleted : Observation
  legallyAppliesToThisFirm : Evidence := .unknown
  deriving Repr

def Entry.active (e : Entry) (a : CommercialBusiness.Assessment) (source : String) : Guard :=
  if e.business != a.business || e.firm.isEmpty || e.registerId.isEmpty then
    .fact "Registerbefund zur konkreten Firma und zu ihrem Unternehmensträger" .unknown [source]
  else .all [
    .fact "Die Eintragung ist rechtlich gerade dieser Firma zugeordnet" e.legallyAppliesToThisFirm [source],
    e.entered.seen a.atTime "Eintragung der Firma im Handelsregister" [source],
    .deny (e.deleted.seen a.atTime "Wirksame Löschung der bezeichneten Eintragung" [source]),
    match e.entered.when?, e.deleted.when? with
    | some start, some finish =>
      if start.noLaterThan finish then .top
      else .fact "Ausgewiesene Löschung liegt vor der zugehörigen Eintragung" .disputed [source]
    | _, _ => .top]

inductive RegisterFile where
  | recorded (entry : Entry)
  | absent (completeForThisBusiness : Evidence)
  | unknown | disputed
  deriving Repr

def RegisterFile.active (file : RegisterFile) (a : CommercialBusiness.Assessment) (source : String) : Guard :=
  match file with
  | .recorded e => e.active a source
  | .absent .yes => .fact "Für diesen Betrieb besteht laut vollständiger Registerprüfung eine Eintragung" .no [source]
  | .absent .disputed | .disputed => .fact "Eintragung oder Vollständigkeit des Registerbefunds ist streitig" .disputed [source]
  | _ => .fact "Registerbefund zur Firma des Unternehmens am Stichtag" .unknown [source]

structure DeletionApplication where
  business : Business
  firm : String
  registerId : String
  filed : Observation
  legallyRequestedByEntrepreneur : Evidence := .unknown
  deriving Repr

def DeletionApplication.qualifies (d : DeletionApplication) (e : Entry)
    (a : CommercialBusiness.Assessment) : Guard := .all [
  .check "Der Antrag betrifft genau dieselbe Firma, Eintragung und Unternehmensinhaberschaft"
    (d.business == e.business && d.firm == e.firm && d.registerId == e.registerId),
  .fact "Der Löschungsantrag ist dem Unternehmer rechtlich zuzurechnen" d.legallyRequestedByEntrepreneur [deletionSource],
  d.filed.seen a.atTime "Der Löschungsantrag ist gestellt" [deletionSource],
  match e.entered.when?, d.filed.when? with
  | some entered, some submitted =>
    .check "Der Antrag betrifft eine bei Antragstellung bereits eingetragene Firma" (entered.noLaterThan submitted)
  | _, _ => .fact "Eintragung und Antragstellung sind zeitlich zugeordnet" .unknown [deletionSource]]

structure Assessment where
  operation : CommercialBusiness.Assessment
  register : RegisterFile := .unknown
  application : Option DeletionApplication := none
  deriving Repr

def Assessment.optionalRegistration (a : Assessment) : Guard :=
  a.operation.smallTrade optionSource

def Assessment.commercialBusiness (a : Assessment) : Guard := .all [
  a.operation.smallTrade entrySource, a.register.active a.operation entrySource]

def Assessment.merchant (a : Assessment) : Guard :=
  .any [a.operation.merchant, a.commercialBusiness]

def Assessment.deletionAvailable (a : Assessment) : Guard := .all [
  a.operation.smallTrade deletionSource,
  a.register.active a.operation deletionSource,
  match a.register, a.application with
  | .recorded e, some application => application.qualifies e a.operation
  | _, _ => .fact "Zugeordneter Antrag des Unternehmers auf Löschung dieser Firma" .unknown [deletionSource]]

def Assessment.findings (a : Assessment) : List (Branch String) :=
  let subject := a.operation.business.operator ++ " · " ++ a.operation.business.id
  let assessmentTime := a.operation.atTime.tick?
  let merchant := a.merchant
  let merchantSources :=
    if a.operation.merchant.established then [CommercialBusiness.merchantSource]
    else if a.commercialBusiness.established then [entrySource]
    else [CommercialBusiness.merchantSource,entrySource]
  let finding (id source outcome : String) (guard : Guard) (effectTime : Option Tick) : Branch String :=
    ⟨id,[source],subject,outcome,guard,if guard.established then effectTime else none⟩
  [finding "commercial-business-by-registration" entrySource "Der Betrieb gilt aufgrund der Eintragung seiner Firma als Handelsgewerbe"
    a.commercialBusiness assessmentTime,
   ⟨"merchant-under-section-one-or-two", merchantSources, subject,
     "Kaufmannseigenschaft nach §§ 1–2 HGB", merchant, if merchant.established then assessmentTime else none⟩,
   finding "optional-commercial-register-entry" optionSource "Der Unternehmer ist nach § 2 zur Eintragung berechtigt. § 2 begründet keine Eintragungspflicht."
    a.optionalRegistration assessmentTime,
   finding "deletion-on-application-available" deletionSource "Der Antrag eröffnet die Löschung der Firma nach § 2 Satz 3"
    a.deletionAvailable assessmentTime]

namespace Examples

open CommercialBusiness.Examples (evaluation establishedTrade)

def smallTrade : CommercialBusiness.Assessment :=
  { establishedTrade with requiresCommercialOrganisation := .no }

def entryTime : Moment := ⟨date("2026-10-12"),0⟩

def entry : Entry :=
  ⟨smallTrade.business,"Kern e.K.","HRA 4221",.occurred entryTime,.absent,.yes⟩

def application : DeletionApplication :=
  ⟨entry.business,entry.firm,entry.registerId,.occurred ⟨date("2026-11-18"),0⟩,.yes⟩

def registered : Assessment := ⟨smallTrade,.recorded entry, some application⟩
def unregistered : Assessment := { registered with register := .absent .yes, application := none }
def grownTrade : Assessment := { registered with operation := establishedTrade }
def foreignFirm : Assessment :=
  let different := { entry with business := ⟨"Betrieb H2","Andere Betreiberin"⟩ }
  { registered with register := .recorded different }
def futureEntry : Assessment :=
  let later := { entry with entered := .occurred ⟨date("2026-12-11"),0⟩ }
  { registered with register := .recorded later }
def deletedFirm : Assessment :=
  let deleted := { entry with deleted := .occurred ⟨date("2026-12-01"),0⟩ }
  { registered with register := .recorded deleted }
def wrongApplication : Assessment :=
  { registered with application := some { application with registerId := "HRA 4222" } }

theorem only_the_active_entry_of_the_identified_firm_supports_section_two :
    registered.commercialBusiness.established ∧
    registered.merchant.established ∧
    unregistered.commercialBusiness.established false ∧
    !foreignFirm.commercialBusiness.established ∧
    !foreignFirm.commercialBusiness.established false ∧
    futureEntry.commercialBusiness.established false ∧
    deletedFirm.commercialBusiness.established false ∧
    grownTrade.commercialBusiness.established false ∧ grownTrade.merchant.established := by decide

theorem optional_registration_does_not_depend_on_an_existing_entry :
    unregistered.optionalRegistration.established ∧
    ({ registered with register := .unknown } : Assessment).optionalRegistration.established ∧
    grownTrade.optionalRegistration.established false ∧
    !({ registered with operation := { smallTrade with requiresCommercialOrganisation := .unknown } } :
      Assessment).optionalRegistration.established := by decide

theorem deletion_requires_the_matching_application_and_continued_small_trade :
    registered.deletionAvailable.established ∧
    grownTrade.deletionAvailable.established false ∧ wrongApplication.deletionAvailable.established false ∧
    deletedFirm.deletionAvailable.established false ∧
    !({ registered with application := none } : Assessment).deletionAvailable.established ∧
    !({ registered with application := none } : Assessment).deletionAvailable.established false := by decide

private def demo (id description : String) (a : Assessment) : PackageCase :=
  ⟨"hgb-register-" ++ id,description,a.findings,evaluation.tick?,[],
    ["Die Prüfung betrifft die Firma des bezeichneten Unternehmens. Eine mögliche Löschung auf Antrag wird getrennt von einer bereits wirksamen Löschung geprüft."]⟩

def cases : List PackageCase := [
  demo "active-entry" "Die Firma des Kleingewerbes ist wirksam eingetragen. Ein zugeordneter Antrag auf Löschung liegt vor." registered,
  demo "no-entry" "Der Gewerbebetrieb erfordert keine kaufmännische Einrichtung. Die vollständige Registerprüfung ergibt keine Eintragung." unregistered,
  demo "future-entry" "Die Registereintragung wird erst nach dem Stichtag wirksam." futureEntry,
  demo "foreign-firm" "Das Registerdokument betrifft ein anderes Unternehmen." foreignFirm,
  demo "grown-business" "Seit der Eintragung hat sich der Betrieb so entwickelt, dass er eine kaufmännische Einrichtung erfordert." grownTrade,
  demo "deleted-entry" "Die Löschung zur genau bezeichneten Eintragung wurde vor dem Stichtag wirksam." deletedFirm,
  demo "wrong-application" "Ein Löschungsantrag ist bekannt. Er bezieht sich auf eine andere Registereintragung." wrongApplication,
  demo "no-application-file" "Die Eintragung ist wirksam. Ob der Unternehmer die Löschung beantragt hat, ist offen."
    { registered with application := none },
  demo "unknown-register" "Der Gewerbebetrieb erfordert keine kaufmännische Einrichtung. Der Registerbefund ist offen."
    { unregistered with register := .unknown }
]

end Examples

def package : Package := ⟨"registered-merchant","Kannkaufmann und Handelsregister nach § 2 HGB",Examples.cases⟩

end GermanLegalLean.HGB.RegisteredMerchant
