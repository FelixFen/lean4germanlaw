import GermanLegalLean.Statutes.HGB.InsolvencyRegister
import GermanLegalLean.Statutes.HGB.CommercialFirmCases
import GermanLegalLean.Statutes.HGB.CommercialRegisterPublicityCases

namespace GermanLegalLean.HGB.InsolvencyRegister

namespace Examples

def opening : DebtorReview :=
  let firm := CommercialFirm.Examples.adopted
  ⟨firm,"IN 21/26",⟨"IN 21/26",firm.operation.business.operator,.opened,.occurred ⟨date("2026-03-10"),0⟩,.yes⟩⟩

def forEvent (event : Event) : DebtorReview := { opening with decision := { opening.decision with event := event } }
def wrongDebtor : DebtorReview := { opening with decision := { opening.decision with debtor := "Andere Person" } }
def wrongProceeding : DebtorReview := { opening with decision := { opening.decision with proceeding := "IN 99/26" } }
def future : DebtorReview :=
  { opening with decision := { opening.decision with effective := .occurred ⟨date("2027-01-01"),0⟩ } }
def invalid : DebtorReview := { opening with decision := { opening.decision with legallyEffective := .no } }
def nonMerchant : DebtorReview := { opening with firm := CommercialFirm.Examples.nonMerchant }
def uncertain : DebtorReview := { opening with decision := { opening.decision with legallyEffective := .unknown } }

def publicityFacts (event : Event) : CommercialRegisterPublicity.PublicityCase :=
  { CommercialRegisterPublicity.Examples.caseFacts with insolvencyFact := some event }

def omission (event : Event) : CommercialRegisterPublicity.NegativePublicity :=
  let original := CommercialRegisterPublicity.Examples.omitted
  { original with register := { original.register with facts := publicityFacts event } }

def inaccurate (event : Event) : CommercialRegisterPublicity.IncorrectPublicity :=
  let original := CommercialRegisterPublicity.Examples.register
  ⟨{ original with facts := publicityFacts event, entryTrue := .no },.no,.statutory⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem official_entry_requires_an_effective_order_in_the_merchants_proceeding :
    opening.recordExOfficio.established ∧ (forEvent .openingReversed).recordExOfficio.established ∧
    wrongDebtor.recordExOfficio.established false ∧ wrongProceeding.recordExOfficio.established false ∧
    future.recordExOfficio.established false ∧ invalid.recordExOfficio.established false ∧ nonMerchant.recordExOfficio.established false ∧
    !(uncertain.recordExOfficio.established || uncertain.recordExOfficio.established false) := by decide

theorem preliminary_appointment_alone_does_not_trigger_entry :
    (forEvent (.provisionalAdministrator .generalProhibition)).recordExOfficio.established ∧
    (forEvent (.provisionalAdministrator .administratorConsent)).recordExOfficio.established ∧
    (forEvent (.provisionalAdministrator .none)).recordExOfficio.established false ∧
    (forEvent (.safeguardLifted .generalProhibition)).recordExOfficio.established ∧
    (forEvent (.safeguardLifted .none)).recordExOfficio.established false := by decide

theorem self_administration_termination_and_supervision_are_covered_by_the_catalogue :
    (forEvent .selfAdministrationOrdered).recordExOfficio.established ∧
    (forEvent .selfAdministrationLifted).recordExOfficio.established ∧
    (forEvent .specificTransactionsRequireConsent).recordExOfficio.established ∧
    (forEvent .proceedingsDiscontinued).recordExOfficio.established ∧
    (forEvent .proceedingsClosed).recordExOfficio.established ∧
    (forEvent .planSupervisionOrdered).recordExOfficio.established ∧
    (forEvent .planSupervisionLifted).recordExOfficio.established ∧
    (forEvent .applicationOnly).recordExOfficio.established false ∧
    (forEvent .rejectedForLackOfAssets).recordExOfficio.established false := by decide

theorem section_fifteen_is_excluded_for_insolvency_facts_even_if_unpublished_or_wrong :
    opening.excludesPublicity.established ∧ invalid.excludesPublicity.established ∧
    (omission .opened).notOpposable.established false ∧ (inaccurate .opened).mayInvoke.established false ∧
    (omission .unrelated).notOpposable.established ∧ (inaccurate .unrelated).mayInvoke.established := by decide

private def row (id details : String) (r : DebtorReview) : BGB.PackageCase :=
  let operation := r.firm.operation
  let assessment : CompanyRegister.Assessment := ⟨operation.business.operator,operation.atTime,operation.pinnedVersionApplies⟩
  let sources := [openingSource,reversalSource,safeguardSource,selfAdministrationSource,conclusionSource,supervisionSource]
  let entries := sources.map fun source =>
    assessment.finding source [source] "Die konkrete Insolvenzentscheidung ist von Amts wegen einzutragen"
      (.all [.check "Die Entscheidung gehört zu dieser gesetzlichen Fallgruppe" (r.decision.event.source == source),
             r.recordExOfficio])
  ⟨"hgb-insolvency-register-" ++ id,details,entries ++ [
    assessment.finding publicitySource [publicitySource] "§ 15 HGB ist für diese Insolvenzregistertatsache ausgeschlossen" r.excludesPublicity],
    operation.atTime.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "opened" "Das Insolvenzgericht eröffnet das Verfahren über das Vermögen des bezeichneten Kaufmanns." opening,
  row "opening-reversed" "Der Eröffnungsbeschluss wird aufgehoben." (forEvent .openingReversed),
  row "general-disposal-prohibition" "Mit Bestellung des vorläufigen Insolvenzverwalters ordnet das Gericht ein allgemeines Verfügungsverbot an." (forEvent (.provisionalAdministrator .generalProhibition)),
  row "provisional-consent" "Verfügungen des Schuldners bedürfen der Zustimmung des vorläufigen Insolvenzverwalters." (forEvent (.provisionalAdministrator .administratorConsent)),
  row "provisional-without-restriction" "Das Gericht bestellt einen vorläufigen Insolvenzverwalter ohne allgemeines Verfügungsverbot oder Zustimmungsvorbehalt." (forEvent (.provisionalAdministrator .none)),
  row "provisional-restriction-open" "Ob gleichzeitig die qualifizierende Verfügungsbeschränkung angeordnet ist, bleibt offen." (forEvent (.provisionalAdministrator .unresolved)),
  row "safeguard-lifted" "Das Gericht hebt die qualifizierende Sicherungsmaßnahme auf." (forEvent (.safeguardLifted .administratorConsent)),
  row "other-measure-lifted" "Das Gericht hebt eine andersartige vorläufige Maßnahme auf." (forEvent (.safeguardLifted .none)),
  row "self-administration-ordered" "Das Gericht ordnet die Eigenverwaltung des Schuldners an." (forEvent .selfAdministrationOrdered),
  row "self-administration-lifted" "Das Gericht hebt die Eigenverwaltung auf." (forEvent .selfAdministrationLifted),
  row "specified-transactions-consent" "Bestimmte Rechtsgeschäfte des Schuldners bedürfen gerichtlicher Anordnung zufolge der Zustimmung des Sachwalters." (forEvent .specificTransactionsRequireConsent),
  row "discontinued" "Das Insolvenzverfahren wird eingestellt." (forEvent .proceedingsDiscontinued),
  row "closed" "Das Insolvenzverfahren wird aufgehoben." (forEvent .proceedingsClosed),
  row "supervision-ordered" "Das Gericht ordnet die Überwachung der Erfüllung des Insolvenzplans an." (forEvent .planSupervisionOrdered),
  row "supervision-lifted" "Das Gericht hebt die Überwachung der Planerfüllung auf." (forEvent .planSupervisionLifted),
  row "application-only" "Der Insolvenzantrag liegt vor, ein Eröffnungsbeschluss ist noch nicht ergangen." (forEvent .applicationOnly),
  row "lack-of-assets" "Das Gericht weist den Eröffnungsantrag mangels Masse ab." (forEvent .rejectedForLackOfAssets),
  row "other-debtor" "Die Eröffnung betrifft das Vermögen eines anderen Schuldners." wrongDebtor,
  row "other-proceeding" "Die Entscheidung ergeht in einem anderen Verfahren." wrongProceeding,
  row "future-opening" "Die Eröffnungsentscheidung wird erst nach dem Stichtag wirksam." future,
  row "false-opening-entry" "Die Registerangabe betrifft eine angebliche Eröffnung, die Entscheidung ist tatsächlich unwirksam." invalid,
  row "not-a-merchant" "Der Schuldner ist kein Kaufmann." nonMerchant,
  row "effect-unresolved" "Die rechtliche Wirksamkeit des Eröffnungsbeschlusses steht noch nicht fest." uncertain
]

end Examples

def package : BGB.Package :=
  ⟨"insolvency-register","Insolvenzentscheidungen im Handelsregister nach § 32 HGB",Examples.cases⟩

end GermanLegalLean.HGB.InsolvencyRegister
