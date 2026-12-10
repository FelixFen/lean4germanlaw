import GermanLegalLean.Statutes.HGB.CompanyRegisterFine
import GermanLegalLean.Statutes.HGB.CompanyRegisterCases

namespace GermanLegalLean.HGB.CompanyRegisterFine
namespace Examples

def base := CompanyRegister.Examples.filer
def omission : Review :=
  ⟨base,"Vorständin der Gesellschaft A",.yes,.occurred ⟨date("2026-03-01"),0⟩,.omitted,.intentional,.yes,.yes⟩
def inaccurate : Review := { omission with transmission := .inaccurate }
def incomplete : Review := { omission with transmission := .incomplete, fault := .reckless }
def proper : Review := { omission with transmission := .proper }
def wrongManner : Review := { omission with transmission := .wrongManner }
def simpleNegligence : Review := { omission with fault := .ordinaryNegligence }
def noFault : Review := { omission with fault := .none }
def faultDisputed : Review := { omission with fault := .disputed }
def transferUnknown : Review := { omission with transmission := .unknown }
def attributionOpen : Review := { omission with personallyResponsible := .unknown }
def differentPerson : Review := { omission with person := "Unbeteiligter Mitarbeiter", personallyResponsible := .no }
def excused : Review := { omission with unlawfulAndBlameworthy := .no }
def notPursuable : Review := { omission with canBePursued := .no }
def futureDuty : Review := { omission with dutyDue := .occurred ⟨date("2027-03-01"),0⟩ }
def agent : Review := { incomplete with filing := CompanyRegister.Examples.commissioned, person := "Geschäftsführerin der Agentur A" }
def nonAgent : Review := { agent with filing := CompanyRegister.Examples.uncommissioned }
def marketFiling := { base with datum := CompanyRegister.Examples.publicMarket }
def marketOmission : Review := { omission with filing := marketFiling }
def duplicateMarketFiling := { base with datum := CompanyRegister.Examples.duplicateInformation }
def duplicateMarket : Review := { omission with filing := duplicateMarketFiling }
def noticeOmission : Review := { omission with filing := { base with datum := CompanyRegister.Examples.notice } }
def gazetteOmission : Review := { omission with filing := CompanyRegister.Examples.gazette }
def authorityOmission : Review := { omission with filing := CompanyRegister.Examples.bafin }
def otherBasis : Proceeding := ⟨base.datum.assessment,.no,.bafin⟩
def bafin : Proceeding := { otherBasis with concernsSection104a := .yes }
def federalOffice : Proceeding := { bafin with authority := .federalOfficeOfJustice }
def stateAuthority : Proceeding := { bafin with authority := .stateAuthority }
def authorityUnknown : Proceeding := { bafin with authority := .unresolved }

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem specified_failures_require_the_responsible_filers_duty :
    omission.transmissionViolation.established ∧ inaccurate.transmissionViolation.established ∧
    incomplete.transmissionViolation.established ∧ agent.transmissionViolation.established ∧
    marketOmission.transmissionViolation.established ∧ noticeOmission.transmissionViolation.established ∧
    gazetteOmission.transmissionViolation.established false ∧ authorityOmission.transmissionViolation.established false ∧
    nonAgent.transmissionViolation.established false ∧ duplicateMarket.transmissionViolation.established false ∧
    proper.transmissionViolation.established false ∧ wrongManner.transmissionViolation.established false ∧
    futureDuty.transmissionViolation.established false := by decide

theorem liability_requires_intent_or_recklessness_and_personal_responsibility :
    omission.offence.established ∧ incomplete.offence.established ∧ simpleNegligence.offence.established false ∧
    noFault.offence.established false ∧ differentPerson.offence.established false ∧ excused.offence.established false ∧
    !(faultDisputed.offence.established || faultDisputed.offence.established false) ∧
    !(attributionOpen.offence.established || attributionOpen.offence.established false) := by decide

theorem ordinary_fine_has_statutory_ceiling_with_owig_adjustment :
    statutoryMaximumCents = 20_000_000 ∧
    (omission.withinOrdinaryFineRange 20_000_000).established ∧
    (omission.withinOrdinaryFineRange 20_000_001).established false ∧
    (incomplete.withinOrdinaryFineRange 10_000_000).established ∧
    (incomplete.withinOrdinaryFineRange 10_000_001).established false ∧
    (omission.withinOrdinaryFineRange 500).established ∧
    (omission.withinOrdinaryFineRange 499).established false ∧
    (notPursuable.withinOrdinaryFineRange 500).established false := by decide

theorem benefit_can_make_ordinary_ceiling_insufficient :
    (omission.regularCeilingMayBeExceeded (some 20_000_000)).established ∧
    (omission.regularCeilingMayBeExceeded (some 19_999_999)).established false ∧
    (incomplete.regularCeilingMayBeExceeded (some 10_000_000)).established := by decide

theorem bafin_is_designated_even_before_offence_is_proved :
    bafin.competent.established ∧ federalOffice.competent.established false ∧ stateAuthority.competent.established false ∧
    otherBasis.competent.established false ∧
    !(authorityUnknown.competent.established || authorityUnknown.competent.established false) := by decide

private def row (id details : String) (r : Review) (p : Proceeding := bafin)
    (fineCents : Nat := 500) (benefitCents : Option Nat := none) : BGB.PackageCase :=
  let a := r.filing.datum.assessment
  ⟨"hgb-company-register-fine-" ++ id,details,[
    a.finding "transmission-violation" [offenceSource,CompanyRegister.filerSource]
      "Die Übermittlungspflicht nach § 8b Abs. 3 Satz 1 Nr. 2 wurde in einer der bezeichneten Formen verletzt"
      r.transmissionViolation,
    a.finding offenceSource [offenceSource] "Die geprüfte Person hat eine Ordnungswidrigkeit nach § 104a HGB begangen"
      r.offence,
    a.finding fineSource [fineSource] "Der Verstoß kann mit Geldbuße geahndet werden"
      r.canFine,
    a.finding "ordinary-fine-range" [fineSource] "Die geprüfte Geldbuße liegt im regulären Rahmen"
      (r.withinOrdinaryFineRange fineCents),
    a.finding "ceiling-exception" [fineSource] "Der reguläre Rahmen kann zur Abschöpfung überschritten werden"
      (r.regularCeilingMayBeExceeded benefitCents),
    p.assessment.finding authoritySource [authoritySource] "Die benannte Verwaltungsbehörde ist für den Vorwurf sachlich zuständig"
      p.competent],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "omission" "Die verantwortliche Person unterlässt die gebotene Übermittlung vorsätzlich." omission,
  row "inaccurate" "Die verantwortliche Person übermittelt wissentlich unrichtige Angaben." inaccurate,
  row "incomplete" "Die verantwortliche Person übermittelt leichtfertig unvollständige Angaben." incomplete,
  row "proper" "Die erforderlichen Daten sind vollständig und richtig übermittelt worden." proper,
  row "wrong-manner" "Die Daten liegen richtig und vollständig vor. Der einzige Vorwurf betrifft die Übermittlungsweise." wrongManner,
  row "simple-negligence" "Eine unterbliebene Übermittlung beruht auf einfacher Fahrlässigkeit." simpleNegligence,
  row "no-fault" "Der Übermittlungsausfall war der verantwortlichen Person nicht vorwerfbar." noFault,
  row "fault-disputed" "Die Frage von Vorsatz oder Leichtfertigkeit ist streitig." faultDisputed,
  row "transfer-open" "Es ist ungeklärt, ob die Daten übermittelt wurden." transferUnknown,
  row "attribution-open" "Welche Person im Unternehmen die Pflicht verantwortet, bleibt offen." attributionOpen,
  row "different-person" "Ein unbeteiligter Mitarbeiter wird für die fehlende Übermittlung geprüft." differentPerson,
  row "excused" "Ein unvermeidbarer Verbotsirrtum schließt die Vorwerfbarkeit aus." excused,
  row "not-pursuable" "Der materielle Tatbestand ist erfüllt. Der Verstoß kann nicht mehr geahndet werden." notPursuable,
  row "future-duty" "Die Übermittlung ist beim Prüfzeitpunkt noch nicht fällig." futureDuty,
  row "deposited-by-agent" "Der zuständige beauftragte Dritte übermittelt zur Hinterlegung bestimmte Unterlagen leichtfertig unvollständig." agent,
  row "no-commission" "Eine Agentur ist für diese Unterlagen nicht beauftragt." nonAgent,
  row "public-market-information" "Eine einschlägige kapitalmarktrechtliche Veröffentlichung fehlt im Unternehmensregister." marketOmission,
  row "already-through-gazette" "Die identische Veröffentlichung wird bereits über Nr. 7 eingestellt." duplicateMarket,
  row "bafin-notice" "Eine einschlägige Mitteilung über eine kapitalmarktrechtliche Veröffentlichung wurde nicht übermittelt." noticeOmission,
  row "gazette-duty" "Es fehlt eine Übermittlung des Bundesanzeigerbetreibers nach § 8b Abs. 3 Satz 1 Nr. 1." gazetteOmission,
  row "bafin-duty" "Es fehlt eine Bekanntmachung der BaFin nach § 8b Abs. 3 Satz 1 Nr. 3." authorityOmission,
  row "intentional-maximum" "Bei Vorsatz wird der reguläre Höchstbetrag von 200.000 Euro geprüft." omission bafin 20_000_000,
  row "above-maximum" "Bei Vorsatz überschreitet der geprüfte Betrag den regulären Höchstbetrag um einen Cent." omission bafin 20_000_001,
  row "reckless-maximum" "Bei Leichtfertigkeit wird der halbierte Höchstbetrag von 100.000 Euro geprüft." incomplete bafin 10_000_000,
  row "above-reckless-maximum" "Bei Leichtfertigkeit überschreitet der geprüfte Betrag den halbierten Höchstbetrag." incomplete bafin 10_000_001,
  row "lower-than-minimum" "Der geprüfte Betrag unterschreitet die Mindestbuße des OWiG." omission bafin 499,
  row "benefit-cannot-be-exceeded" "Der wirtschaftliche Vorteil erreicht den regulären Höchstbetrag." omission bafin 20_000_000 (some 20_000_000),
  row "benefit-within-range" "Der wirtschaftliche Vorteil kann innerhalb des regulären Rahmens überstiegen werden." omission bafin 20_000_000 (some 19_999_999),
  row "bafin-open-merits" "Die BaFin ist mit dem Vorwurf befasst. Die Tat muss noch festgestellt werden." faultDisputed,
  row "federal-office-of-justice" "Das Bundesamt für Justiz wird als zuständige Bußgeldbehörde für § 104a HGB geprüft." omission federalOffice,
  row "state-authority" "Die Zuständigkeit einer Landesbehörde für § 104a HGB wird geprüft." omission stateAuthority,
  row "another-proceeding" "Die BaFin ist in einem Verfahren mit anderer Rechtsgrundlage befasst." omission otherBasis,
  row "unknown-authority" "Die befasste Verwaltungsbehörde ist noch nicht ermittelt." omission authorityUnknown
]

end Examples

def package : BGB.Package :=
  ⟨"company-register-fine","Ordnungswidrige Übermittlung, Bußgeldrahmen und Zuständigkeit nach § 104a HGB",Examples.cases⟩

end GermanLegalLean.HGB.CompanyRegisterFine
