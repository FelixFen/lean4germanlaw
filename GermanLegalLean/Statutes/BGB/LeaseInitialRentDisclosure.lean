import GermanLegalLean.Statutes.BGB.LeaseInitialRentExceptions
import GermanLegalLean.Statutes.BGB.LeaseNoticeEvidence
import GermanLegalLean.Statutes.BGB.Form

namespace GermanLegalLean.BGB.LeaseInitialRentDisclosure

open LeaseOperatingCosts (fact gap observed)
open LeaseInitialRentExceptions (InitialRentContext InitialRentExceptions ExceptionGround)
open LeaseObligationsAndRentReduction (LeaseRef)
open PerformanceBreach (Occurrence)
open LeaseNoticeEvidence (Access)
open Obligations (Datum)
open AvoidanceGrounds (Moment)
open Std.Internal (Rat mkRat)

abbrev infoSource := "bgb.556g.1a.1.unsolicited-information-before-tenants-declaration"
abbrev priorInfoSource := "bgb.556g.1a.1.1.information-on-the-amount-of-prior-rent"
abbrev modernInfoSource := "bgb.556g.1a.1.2.information-on-recent-modernisation"
abbrev useInfoSource := "bgb.556g.1a.1.3.information-on-new-use-and-first-letting"
abbrev comprehensiveInfoSource := "bgb.556g.1a.1.4.information-on-first-rental-after-comprehensive-modernisation"
abbrev omissionSource := "bgb.556g.1a.2.landlord-cannot-rely-on-undisclosed-exception"
abbrev waitingSource := "bgb.556g.1a.3.missing-information-cured-subject-to-two-year-wait"
abbrev wrongFormSource := "bgb.556g.1a.4.form-defect-cured-by-proper-information"
abbrev formSource := "bgb.556g.4.1.all-listed-declarations-require-text-form"

def emit (id : String) (refs : List String) (subject outcome : String) (g : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨"556g-" ++ id,refs,subject,outcome,g,if g.established then time else none⟩

def informationSource : ExceptionGround → String
  | .formerRent => priorInfoSource
  | .recentModernisation => modernInfoSource
  | .newUnit => useInfoSource
  | .comprehensiveModernisation => comprehensiveInfoSource

structure TenantsContractDeclaration where
  lease : LeaseRef
  tenant : String
  made : Occurrence
  legallyTheRelevantDeclarationOfThisTenant : Evidence := .unknown
  deriving Repr

def TenantsContractDeclaration.applies (t : TenantsContractDeclaration) (r : InitialRentContext) : Guard :=
  if t.lease != r.key || t.tenant != r.key.tenant then
    gap infoSource "Abgabe der Vertragserklärung eben dieses Mieters für diesen Vertrag"
  else .all [observed t.made r.reviewedAt infoSource "Vertragserklärung wurde vom Mieter abgegeben",
    fact infoSource "Es liegt die rechtlich einschlägige Vertragserklärung dieses Mieters vor" t.legallyTheRelevantDeclarationOfThisTenant]

structure ExceptionInformation where
  lease : LeaseRef
  ground : ExceptionGround
  id : String
  landlord : String
  tenant : String
  access : Option Access := none
  dayOfReceipt : Datum Deadlines.Date := .unknown
  form : Form.DeclarationFacts
  legallyAdequateInformationAboutThisGround : Evidence := .unknown
  unsolicited : Evidence := .unknown
  disclosedPriorRentCents : Datum Nat := .unknown
  precededTenantsDeclarationAtSameTick : Evidence := .unknown
  deriving Repr

def ExceptionInformation.assigned (i : ExceptionInformation) (r : InitialRentContext) (g : ExceptionGround) : Guard :=
  let src := informationSource g
  if i.lease != r.key || i.id.isEmpty || i.landlord != r.key.landlord || i.tenant != r.key.tenant || i.ground != g then
    gap src "Auskunft dieses Vermieters an diesen Mieter zu genau diesem Vertrag und Ausnahmetatbestand"
  else .top

def ExceptionInformation.receipt (i : ExceptionInformation) (r : InitialRentContext) : Guard × Option Tick :=
  Access.recorded i.access i.id i.tenant r.reviewedAt infoSource

def ExceptionInformation.content (i : ExceptionInformation) (r : InitialRentContext) (e : InitialRentExceptions)
    (g : ExceptionGround) : Guard :=
  let src := informationSource g
  let priorAmount := match g with
    | .formerRent => match e.formerRent.bind (·.quantities r) with
      | some amount => i.disclosedPriorRentCents.checked "Als Vormiete bekanntgegebener monatlicher Betrag" [src] fun cents =>
          .check "Die bekanntgegebene Vormiete stimmt mit der für diese Wohnung einschlägigen Vormiete überein"
            (cents == amount.legallyRelevantPriorRentCents)
      | none => gap src "Maßgeblich feststehender Betrag der Vormiete für diese Wohnung"
    | _ => .top
  .all [i.assigned r g,priorAmount,
    fact src s!"Die Auskunft teilt den gesetzlich bezeichneten Umstand rechtlich hinreichend mit ({g.label})"
      i.legallyAdequateInformationAboutThisGround]

def ExceptionInformation.beforeTenantsDeclaration (i : ExceptionInformation) (t : TenantsContractDeclaration)
    (r : InitialRentContext) : Guard :=
  let (receipt,time) := i.receipt r
  let before := match time,t.made.established with
    | some seen,.yes => AssignmentDebtorProtection.precedes seen t.made.atTime i.precededTenantsDeclarationAtSameTick
        "Die Auskunft ist dem Mieter vor Abgabe seiner Vertragserklärung zugegangen" infoSource
    | _,_ => gap infoSource "Rechtlich einschlägige zeitliche Reihenfolge von Zugang und Abgabe der Vertragserklärung"
  .all [t.applies r,receipt,before,
    fact infoSource "Der Vermieter hat diese Auskunft unaufgefordert erteilt" i.unsolicited]

def ExceptionInformation.requiredForm (i : ExceptionInformation) : Guard :=
  Form.textForm {declarations := .single i.form}

def ExceptionInformation.priorSubstance (i : ExceptionInformation) (r : InitialRentContext) (e : InitialRentExceptions)
    (t : TenantsContractDeclaration) (g : ExceptionGround) : Guard :=
  .all [i.content r e g, i.beforeTenantsDeclaration t r]

def ExceptionInformation.corrective (i : ExceptionInformation) (r : InitialRentContext) (e : InitialRentExceptions)
    (t : TenantsContractDeclaration) (g : ExceptionGround) : Guard :=
  let (proof,received) := i.receipt r
  let follows := match received,t.made.established with
    | some time,.yes => .check "Die ordnungsgemäße nachgeholte Auskunft geht nach der Abgabe der Vertragserklärung zu"
        (t.made.atTime < time)
    | _,_ => gap waitingSource "Für die nachgeholte Mitteilung einschlägiger Zugang und Abgabe der Vertragserklärung"
  .all [i.content r e g,i.requiredForm,proof,t.applies r,follows]

def ExceptionInformation.firstDayAfterTwoYearBar (i : ExceptionInformation) (r : InitialRentContext) : Option Tick := do
  let time ← (i.receipt r).2
  let date ← i.dayOfReceipt.value?
  let start ← ((⟨date,0⟩ : Moment).tick?)
  let next ← ((⟨date.addDays 1,0⟩ : Moment).tick?)
  if time < start || next ≤ time then none else do
    let grace ← (Deadlines.periodEnd date .event (.years 2)).toOption
    (⟨grace.lastDay.addDays 1,0⟩ : Moment).tick?

structure InformationDossier where
  lease : LeaseRef
  ground : ExceptionGround
  prior : Option ExceptionInformation := none
  later : Option ExceptionInformation := none
  examinedAllPriorOpportunitiesAndDisclosures : Evidence := .unknown
  examinedAllLaterRemedies : Evidence := .unknown
  deriving Repr

def InformationDossier.paths (v : InformationDossier) (r : InitialRentContext) (e : InitialRentExceptions)
    (t : TenantsContractDeclaration) (g : ExceptionGround) : Guard × Guard × Guard × Guard :=
  if v.lease != r.key || v.ground != g then
    let missing := gap infoSource "Auskunftsakte genau dieses Vertrags und Ausnahmetatbestands"
    (missing,missing,missing,missing)
  else
    let priorRecord := match v.prior with
      | some i => i.priorSubstance r e t g
      | none => .bottom
    let unknownPrior := fact infoSource "Weitere inhaltlich hinreichende Vorabinformationen könnten vorliegen"
      (absentEvidence v.examinedAllPriorOpportunitiesAndDisclosures)
    let good := .any [match v.prior with | some i => .all [priorRecord,i.requiredForm] | none => .bottom,unknownPrior]
    let formOnly := .all [.deny good,priorRecord,match v.prior with | some i => .deny i.requiredForm | none => .bottom]
    let omitted := .deny (.any [priorRecord,unknownPrior])
    let corrected := .any [match v.later with | some i => i.corrective r e t g | none => .bottom,
      fact waitingSource "Weitere ordnungsgemäß nachgeholte Auskunft ist möglich" (absentEvidence v.examinedAllLaterRemedies)]
    (good,formOnly,omitted,corrected)

def InformationDossier.waitedTwoYears (v : InformationDossier) (r : InitialRentContext) : Guard :=
  match v.later.bind (·.firstDayAfterTwoYearBar r) with
  | some start => .check "Zwei Jahre nach Nachholung sind bis zum Beurteilungszeitpunkt abgelaufen" (start ≤ r.reviewedAt)
  | none => gap waitingSource "Kalendarischer Zugang der qualifizierten Nachholung und Ablauf der Wartezeit"

def InformationDossier.mayRely (v : InformationDossier) (r : InitialRentContext) (e : InitialRentExceptions)
    (t : TenantsContractDeclaration) (g : ExceptionGround) : Guard :=
  let (good,formOnly,omitted,corrected) := v.paths r e t g
  .any [good,.all [formOnly,corrected],.all [omitted,corrected,v.waitedTwoYears r]]

def disclosureNeeded (r : InitialRentContext) (e : InitialRentExceptions) (g : ExceptionGround) : Guard :=
  let values := match r.standardCap,r.rent.initialRentMonthlyCents.value? with
    | some ordinary,some promised =>
      let permittedAboveOrdinaryRule := match g with
        | .newUnit | .comprehensiveModernisation => Guard.top
        | .formerRent | .recentModernisation => match e.exceptionalCap r g with
          | some ceiling => .check "Der konkret geprüfte Ausnahmetatbestand kann einen Betrag über der regulären Grenze rechtfertigen"
              (ordinary < ceiling)
          | none => gap infoSource "Materieller Höchstbetrag des konkret bezeichneten Ausnahmetatbestands"
      .all [permittedAboveOrdinaryRule,
        .check "Die vereinbarte Anfangsmiete liegt über der regulären Grenze nach § 556d Abs. 1"
          (ordinary < mkRat (Int.ofNat promised) 1)]
    | _,_ => gap infoSource "Vereinbarte Anfangsmiete und die reguläre Grenze in der Mietpreisprüfung"
  .all [r.regulated infoSource,e.material r g,values]

def disclosureFindings (v : InformationDossier) (r : InitialRentContext) (e : InitialRentExceptions)
    (t : TenantsContractDeclaration) (g : ExceptionGround) : List (Branch String) :=
  let (proper,formOnly,omitted,corrected) := v.paths r e t g
  let needed := disclosureNeeded r e g
  let subject := r.subject ++ " · " ++ g.label
  let source := informationSource g
  let permissible := v.mayRely r e t g
  [emit "information-on-the-identified-rent-exception-is-required" [source,infoSource,formSource] subject
      "Der Vermieter muss zum bezeichneten Ausnahmetatbestand unaufgefordert vor der Vertragserklärung des Mieters in Textform Auskunft erteilen."
      (.all [needed,t.applies r]) (some r.reviewedAt),
   emit "prior-information-in-text-form-fits-the-exception" [source,infoSource,formSource] subject
      "Die inhaltlich und formell einschlägige Auskunft wurde vor der Vertragserklärung des Mieters unaufgefordert erteilt."
      (.all [e.material r g,proper]) (some r.reviewedAt),
   emit "landlord-cannot-rely-on-an-omitted-disclosure" [omissionSource,waitingSource,source] subject
      "Auf diesen materiellen Ausnahmetatbestand kann sich der Vermieter wegen unterbliebener Auskunft im geprüften Zeitraum noch nicht berufen."
      (.all [needed,omitted,.deny permissible]) (some r.reviewedAt),
   emit "missing-disclosure-reliance-after-two-year-bar" [waitingSource,source,formSource] subject
      "Nachgeholte Auskunft und die abgelaufene Zweijahressperre erlauben jetzt insoweit die Berufung auf den Ausnahmetatbestand."
      (.all [needed,omitted,corrected,v.waitedTwoYears r]) (some r.reviewedAt),
   emit "form-defect-cured-by-subsequent-correct-form" [wrongFormSource,source,formSource] subject
      "Die gegebene Auskunft war formfehlerhaft. Die nachgeholte gesetzliche Form ermöglicht die Berufung auf diesen Ausnahmetatbestand."
      (.all [needed,formOnly,corrected]) (some r.reviewedAt)]

end GermanLegalLean.BGB.LeaseInitialRentDisclosure
