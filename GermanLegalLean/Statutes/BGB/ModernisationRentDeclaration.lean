import GermanLegalLean.Statutes.BGB.ModernisationRentIncrease
import GermanLegalLean.Statutes.BGB.LeaseNoticeEvidence

namespace GermanLegalLean.BGB.ModernisationRentDeclaration

open AvoidanceGrounds (Moment Observation)
open Deadlines (Date dateText)
open LeaseNoticeEvidence (Access)
open LeaseObligationsAndRentReduction (ProjectRef)
open ModernisationFollowUp (closeOfFollowingMonth)
open ModernisationHardship (Dossier)
open ModernisationRentIncrease (fact gap finding noticeDossierBound announcedVariance)
open ResidentialRentAgreements (Scope ProtectedRentClause)

abbrev textSource := "bgb.559b.1.1.text-form-to-the-tenant"
abbrev calculationSource := "bgb.559b.1.2.calculated-from-incurred-costs"
abbrev explanationSource := "bgb.559b.1.2.explained-under-559-and-559a"
abbrev standardSource := "bgb.559b.1.3.corresponding-use-of-recognised-standard-values"
abbrev effectiveSource := "bgb.559b.2.1.rent-due-at-start-of-third-month"
abbrev absentNoticeSource := "bgb.559b.2.2.1.six-month-extension-for-missing-required-announcement"
abbrev excessSource := "bgb.559b.2.2.2.six-month-extension-for-over-ten-percent-excess"
abbrev protectionSource := "bgb.559b.3.1.adverse-agreement-ineffective"

inductive ExplanationMethod where
  | specificToTheWorks
  | standardValues (identifiedRating feature : String) (generallyRecognizedAndCorrectlyAssigned : Evidence)
  | unknown | disputed
  deriving Repr

structure Declaration where
  project : ProjectRef
  id : String
  sender : String
  recipient : String
  made : Observation
  claimedReceipt : Observation
  access : Option Access := none
  text : Form.DeclarationFacts
  calculationUsesActualCostsOfThisMeasure : Evidence := .unknown
  showsAmountsAndAllocationsUnder559And559a : Evidence := .unknown
  explanationMethod : ExplanationMethod := .unknown
  deriving Repr

def Declaration.subject (e : Declaration) : String := e.project.lease.subject ++ " · " ++ e.id

def Declaration.bound (e : Declaration) (r : ModernisationRentIncrease.Review) : Guard :=
  if e.project != r.increase.project || e.id != r.increase.id || e.sender != r.increase.landlord || e.recipient != r.increase.tenant then
    gap textSource "Erklärung, Vermieter, Mieter und geltend gemachte Erhöhung für dieselbe Modernisierung"
  else r.increase.bound r.works

def Declaration.textForm (e : Declaration) (r : ModernisationRentIncrease.Review) (s : Scope) : Guard := .all [
  e.bound r,s.during e.made textSource,e.made.seen s.atTime "Abgabe gerade dieser Erhöhungserklärung" [textSource],
  Form.textForm {declarations := .single e.text}]

def Declaration.receipt (e : Declaration) (r : ModernisationRentIncrease.Review) (s : Scope) : Guard × Option Moment :=
  let base := Guard.all [e.bound r,s.during e.claimedReceipt textSource,
    e.claimedReceipt.seen s.atTime "Zugang der konkret bezeichneten Erhöhungserklärung" [textSource]]
  match s.atTime.tick?,e.made.when?,e.claimedReceipt.when? with
  | some reviewed,some given,some claimed =>
    let (proof,seen) := Access.recorded e.access e.id e.recipient reviewed textSource
    let result := Guard.all [base,proof,
      if seen == claimed.tick? && given.noLaterThan claimed then .top
      else if seen.isSome then fact textSource "Erklärungsabgabe, angegebener Zugang und amtlich geprüfter Zugang widersprechen sich" .disputed
      else gap textSource "Rechtlich bestätigter Zugang an den Empfänger dieser Erklärung"]
    (result,if result.established then some claimed else none)
  | _,_,_ => (.all [base,gap textSource "Abgabe, Zugang und Bewertungszeitpunkt"],none)

def Declaration.calculation (e : Declaration) (r : ModernisationRentIncrease.Review) (s : Scope) : Guard := .all [
  e.bound r,r.works.completed s,
  (match r.works.completion.when?,e.made.when? with
   | some completion,some issued => .check "Die bezifferte Erklärung folgt auf die Beendigung der Modernisierung"
       (completion.noLaterThan issued)
   | _,_ => gap calculationSource "Abschluss der Arbeiten liegt vor der Erhöhungsberechnung"),
  fact calculationSource "Die Erklärung berechnet genau diese Erhöhung aus tatsächlich für die Maßnahme entstandenen Kosten"
    e.calculationUsesActualCostsOfThisMeasure,
  r.increase.monthlyCents.checked "In der Erklärung bezifferter Monatsmehrbetrag" [calculationSource] (fun amount =>
    .check "Die Erklärung beziffert eine Erhöhung" (0 < amount))]

def Declaration.recognisedValues (e : Declaration) (r : ModernisationRentIncrease.Review) (s : Scope) : Guard :=
  match e.explanationMethod with
  | .standardValues rating feature verified => .all [e.bound r,
    .any [r.works.measure.category s.lease .finalEnergy,r.works.measure.category s.lease .primaryEnergyOrClimate],
    .check "Pauschalwert und sein konkretes Merkmal der Maßnahme sind bezeichnet" (!rating.isEmpty && !feature.isEmpty),
    fact standardSource "Der verwendete Pauschalwert ist allgemein anerkannt und dem geprüften Merkmal der Maßnahme zugeordnet" verified]
  | .specificToTheWorks => .bottom
  | .unknown => gap standardSource "Art der verwendeten Angaben zu den energetischen Merkmalen"
  | .disputed => fact standardSource "Verwendung oder gesetzliche Eignung der Pauschalwerte ist streitig" .disputed

def Declaration.explained (e : Declaration) (r : ModernisationRentIncrease.Review) (s : Scope) : Guard := .all [
  e.bound r,
  fact explanationSource "Die Erklärung erläutert Kosten, Erhaltungsanteile, Wohnungsverteilung und Drittmittel nach §§ 559 und 559a"
    e.showsAmountsAndAllocationsUnder559And559a,
  match e.explanationMethod with
  | .specificToTheWorks => .top
  | _ => e.recognisedValues r s]

def Declaration.complies (e : Declaration) (r : ModernisationRentIncrease.Review) (s : Scope) : Guard := .all [
  e.textForm r s,e.calculation r s,e.explained r s,(e.receipt r s).1]

structure PreviousAnnouncement where
  anyRecognisedStandardValuesWereUsedLawfully : Evidence := .unknown
  deriving Repr

def PreviousAnnouncement.complied (a : PreviousAnnouncement) (r : ModernisationRentIncrease.Review) (s : Scope) : Guard :=
  let d := r.hardship.dossier
  .all [noticeDossierBound d r.works s absentNoticeSource,
    .any [d.review.minorException s.lease,
      .all [d.compliantAnnouncement s.lease,
        fact absentNoticeSource "Verwendete Pauschalwerte der ursprünglichen Ankündigung genügen erforderlichenfalls § 555c Abs. 3"
          a.anyRecognisedStandardValuesWereUsedLawfully,
        match d.announcement.record?.bind (·.notice.receipt.when?) with
        | some receipt => d.review.beginning.meetsLeadTime receipt d.review.assessment
        | none => gap absentNoticeSource "Belegter Zugang der vorgeschriebenen Ankündigung vor dem tatsächlichen Beginn"]]]

def PreviousAnnouncement.extension (a : PreviousAnnouncement) (r : ModernisationRentIncrease.Review) (s : Scope) : Guard := .all [
  noticeDossierBound r.hardship.dossier r.works s absentNoticeSource,
  .any [.deny (a.complied r s),announcedVariance r.increase r.hardship.dossier r.works s excessSource]]

def firstChargedDay (received : Date) (extended : Bool) : Date :=
  (closeOfFollowingMonth received (if extended then 8 else 2)).lastDay.addDays 1

def Declaration.commencement (e : Declaration) (a : PreviousAnnouncement) (r : ModernisationRentIncrease.Review)
    (s : Scope) : Option Date := do
  let receipt ← (e.receipt r s).2
  if !(e.complies r s).established then none else
    let extension := a.extension r s
    if extension.established then some (firstChargedDay receipt.day true)
    else if extension.established false then some (firstChargedDay receipt.day false)
    else none

def Declaration.owed (e : Declaration) (a : PreviousAnnouncement) (r : ModernisationRentIncrease.Review) (s : Scope) : Guard :=
  .all [e.complies r s,r.permits s,
    match e.commencement a r s with
    | some day => .check s!"Die Erhöhung wird ab dem gesetzlichen Termin {dateText day} geschuldet" (day == r.increase.effectiveDay)
    | none => gap effectiveSource "Anwendbare normale oder verlängerte Frist für diese Erklärung"]

def Declaration.findings (e : Declaration) (a : PreviousAnnouncement) (r : ModernisationRentIncrease.Review)
    (s : Scope) : List (Branch String) :=
  let recordedDate := (e.receipt r s).2.bind Moment.tick?
  let effective := e.commencement a r s
  [finding "559b-text-form-and-access" [textSource] e.subject
      "Die Erklärung in Textform ist dem Mieter für diese Erhöhung rechtlich belegt zugegangen."
      (.all [e.textForm r s,(e.receipt r s).1]) recordedDate,
   finding "559b-calculated-from-actual-costs" [calculationSource] e.subject
     "Das Schreiben berechnet den Mehrbetrag aufgrund der für die Arbeiten entstandenen Kosten."
     (e.calculation r s) recordedDate,
   finding "559b-costs-and-funds-explained" [explanationSource] e.subject
     "Die Erklärung erläutert die Berechnung nach §§ 559 und 559a."
     (e.explained r s) recordedDate,
   finding "559b-recognised-standard-values" [standardSource] e.subject
     "Die bezeichneten Pauschalwerte sind für diese Erklärung entsprechend § 555c Abs. 3 zulässig."
     (e.recognisedValues r s) recordedDate,
   finding "559b-extension-for-deficient-announcement" [absentNoticeSource] e.subject
     "Die Frist verlängert sich um sechs Monate wegen fehlender oder mangelhafter vorgeschriebener Ankündigung."
     (.all [e.complies r s,noticeDossierBound r.hardship.dossier r.works s absentNoticeSource,.deny (a.complied r s)]) recordedDate,
   finding "559b-extension-for-over-ten-percent" [excessSource] e.subject
     "Die Frist verlängert sich um sechs Monate wegen einer Überschreitung der angekündigten Erhöhung um mehr als zehn Prozent."
     (.all [e.complies r s,announcedVariance r.increase r.hardship.dossier r.works s excessSource]) recordedDate,
   finding "559b-increased-rent-owed-from-determined-day" [effectiveSource] e.subject
     (match effective with
      | some day => s!"Die aufgrund dieser Erklärung geschuldete erhöhte Miete beginnt am {dateText day}."
      | none => "Der gesetzliche Beginn der erhöhten Miete ist in dieser Akte offen.")
     (e.owed a r s) (effective.bind fun day => (⟨day,0⟩ : Moment).tick?)]

def protectedClause (p : ProtectedRentClause) (s : Scope) : Branch String :=
  finding "559b-adverse-agreement" [protectionSource] (p.agreement.lease.subject ++ " · " ++ p.agreement.id)
    "Die zum Nachteil des Mieters abweichende Abrede zu Erklärung oder Frist ist unwirksam."
    (p.ineffectiveUnder s protectionSource) s.atTime.tick?

namespace Examples

open ModernisationRentIncrease.Examples (date point tick key project scope ordinaryDay extendedDay durable regular changed)

private def issued := point 2027 8 4
private def received := point 2027 8 14
private def prior : PreviousAnnouncement := ⟨.yes⟩
private def declaration : Declaration := ⟨project,regular.increase.id,key.landlord,key.tenant,.occurred issued,
  .occurred received,some (.assessed ⟨regular.increase.id,key.tenant,⟨tick issued,tick received,.yes,.yes⟩,.yes⟩),
  durable,.yes,.yes,.specificToTheWorks⟩
private def useStandard : Declaration := {declaration with
  explanationMethod := .standardValues "Anerkannter Kennwert K18" "Wärmedurchgang der Außenwand" .yes}

private def missingAnnouncement : ModernisationRentIncrease.Review := {changed regular extendedDay 6000 with
  hardship := {regular.hardship with dossier := {regular.hardship.dossier with announcement := .confirmedAbsent}}}
private def unknownAnnouncement : ModernisationRentIncrease.Review := {regular with
  hardship := {regular.hardship with dossier := {regular.hardship.dossier with announcement := .unknown}}}
private def minorWithoutAnnouncement : ModernisationRentIncrease.Review := {changed missingAnnouncement ordinaryDay 800 with
  hardship := {missingAnnouncement.hardship with dossier := {missingAnnouncement.hardship.dossier with
    review := {missingAnnouncement.hardship.dossier.review with
      negligibleInterferenceWithThisProperty := .yes
      leadsOnlyToNegligibleRentIncrease := .yes}}}}
private def bothPotentialReasons : ModernisationRentIncrease.Review := {changed regular extendedDay 6051 with
  hardship := {regular.hardship with dossier := {regular.hardship.dossier with
    review := {regular.hardship.dossier.review with beginning := .occurred (point 2027 3 20)}}}}

set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

theorem form_cost_calculation_explanation_and_access_are_required_independently :
    declaration.commencement prior regular scope = some ordinaryDay ∧
    (declaration.complies regular scope).established = true ∧
    (useStandard.complies regular scope).established = true ∧
    ({declaration with text := {durable with readable := .no}}.complies regular scope).established false = true ∧
    ({declaration with showsAmountsAndAllocationsUnder559And559a := .no}.complies regular scope).established false = true ∧
    ({declaration with calculationUsesActualCostsOfThisMeasure := .no}.complies regular scope).established false = true ∧
    ({declaration with access := none}.commencement prior regular scope) = none ∧
    ({useStandard with explanationMethod := .standardValues "Kennwert-N" "Wärmedurchgang" .no}.complies regular scope).established false =
      true := by decide

theorem due_date_changes_once_when_either_extension_ground_applies :
    let exact := changed regular ordinaryDay 6050
    let excess := changed regular extendedDay 6051
    firstChargedDay (date 2027 11 30) false = date 2028 2 1 ∧
    firstChargedDay received.day true = extendedDay ∧
    declaration.commencement prior exact scope = some ordinaryDay ∧
    (declaration.owed prior exact scope).established = true ∧
    declaration.commencement prior excess scope = some extendedDay ∧
    (declaration.owed prior missingAnnouncement scope).established = true ∧
    (declaration.owed prior minorWithoutAnnouncement scope).established = true ∧
    declaration.commencement prior bothPotentialReasons scope = some extendedDay ∧
    declaration.commencement prior unknownAnnouncement scope = none := by decide

private def clause : ProtectedRentClause := ⟨⟨key,"Verzicht auf Erklärungsfrist",key.landlord,key.tenant,
  regular.increase.rentComponent,.occurred (point 2027 1 1),.yes⟩,.yes⟩

theorem tenant_adverse_departure_from_the_rules_is_ineffective :
    (protectedClause clause scope).supported = true ∧
    (protectedClause {clause with harmsTenantByDepartingFromThisProvision := .no} scope).guard.established false =
      true := by decide

private def demo (id description : String) (r : ModernisationRentIncrease.Review) (e : Declaration := declaration) : PackageCase :=
  ⟨"MRD-" ++ id,description,e.findings prior r scope,scope.atTime.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "MATERIELL-UND-FORMGERECHT" "Die bezifferte Modernisierungserklärung geht am 14. August zu. Die angekündigte Erhöhung wird um weniger als zehn Prozent überschritten. Die geschuldete Miete beginnt im November." regular,
  demo "ZUGANG-OFFEN" "Ein sicher zugeordneter Zugangsbeleg für die Textformerklärung fehlt." regular {declaration with access := none},
  demo "RECHNUNG-OHNE-TATSAECHLICHE-KOSTEN" "Die Erhöhungsberechnung verwendet entgegen der Feststellung nur geplante Aufwendungen ohne Bezug zu den tatsächlich entstandenen Kosten." regular {declaration with calculationUsesActualCostsOfThisMeasure := .no},
  demo "DRITTMITTEL-NICHT-ERLAEUTERT" "Die Erhöhungserklärung erläutert die berechneten Abzüge der zugeordneten Drittmittel nicht." regular {declaration with showsAmountsAndAllocationsUnder559And559a := .no},
  demo "PAUSCHALWERTE-FUER-ENERGETISCHE-MASSNAHME" "Die Erklärung beziffert die tatsächlich entstandenen Kosten und beschreibt die energetische Beschaffenheit mit einem anerkannten Pauschalwert." regular useStandard,
  demo "KEINE-VORGESCHRIEBENE-ANKUENDIGUNG" "Die umfangreiche Maßnahme wurde nicht angekündigt. Nach Zugang im August ist der gesetzliche Eintritt der erhöhten Miete im folgenden Mai." missingAnnouncement,
  demo "GERINGFUEGIGE-MASSNAHME" "Einwirkung und Mehrbetrag sind nur unerheblich. Die Akte weist für diese Maßnahme trotz fehlender Ankündigung keinen Fristverlängerungsgrund aus." minorWithoutAnnouncement,
  demo "GENAU-ZEHN-PROZENT" "Die im August erklärte Erhöhung liegt genau zehn Prozent über der ordnungsgemäß angekündigten Erhöhung." (changed regular ordinaryDay 6050),
  demo "UEBER-ZEHN-PROZENT" "Die im August erklärte Erhöhung liegt einen Cent über der zulässigen Zehnprozentabweichung. Die Frist verlängert sich bis zum folgenden Mai." (changed regular extendedDay 6051),
  demo "BEIDE-VERLAENGERUNGSGRUENDE" "Der Arbeitsbeginn unterschreitet die Mindestvorlaufzeit. Zugleich übersteigt der verlangte Betrag die frühere Ankündigung um mehr als zehn Prozent." bothPotentialReasons,
  demo "ANKUENDIGUNGSSTAND-OFFEN" "Ob und mit welchem Inhalt eine Ankündigung zugegangen ist, bleibt offen. Der gesetzliche Wirksamkeitstag lässt sich noch nicht bestimmen." unknownAnnouncement,
  ⟨"MRD-NACHTEILIGER-FRISTVERZICHT","Eine nachteilige Klausel verkürzt die für die Erhöhung geltende Frist.",
    [protectedClause clause scope],scope.atTime.tick?,[],[]⟩
]

end Examples

def package : Package := ⟨"modernisation-rent-declaration", "Erklärung und Beginn der Modernisierungsmiete § 559b BGB", Examples.cases⟩

end GermanLegalLean.BGB.ModernisationRentDeclaration
