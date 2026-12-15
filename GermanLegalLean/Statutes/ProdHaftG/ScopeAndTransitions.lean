import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.ProdHaftG.ScopeAndTransitions

open BGB (Branch Package PackageCase)

abbrev priorSource := "prodhaftg.14.1.prior-exclusion-prohibited"
abbrev voidSource := "prodhaftg.14.1.conflicting-agreements-void"
abbrev medicinalSource := "prodhaftg.15.1.medicinal-products-excluded"
abbrev otherLiabilitySource := "prodhaftg.15.2.other-liability-preserved"
abbrev transitionSource := "prodhaftg.16.1.pre-commencement-products-excluded"
abbrev ordinanceSource := "prodhaftg.17.1.ordinance-power-amounts-and-cap-repeal"
abbrev berlinSource := "prodhaftg.18.1.berlin-application"
abbrev berlinOrdinanceSource := "prodhaftg.18.1.berlin-ordinances"
abbrev repealSource := "prodhaftg.19.1.repeal-9-december-2026"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

/-- Datumscode YYYYMMDD; die numerische Ordnung entspricht der Kalenderordnung
    für gültige Daten. Zeitkomponenten werden nicht modelliert. -/
def repealDateCode : Nat := 20261209

structure Facts where
  subject : String := "Vereinbarung oder Produkt"
  priorExclusionAgreement : Evidence := .unknown
  drugForHumans : Evidence := .unknown
  drugSuppliedToConsumerInScope : Evidence := .unknown
  drugApprovalRequiredOrExempt : Evidence := .unknown
  personKilledOrInjuredByDrug : Evidence := .unknown
  otherStatuteLiabilityBasis : Evidence := .unknown
  marketedTick : Nat := 2000
  commencementTick : Nat := 1990
  directiveImplementationRequired : Evidence := .unknown
  berlinStatuteAsProvided : Evidence := .unknown
  berlinOrdinanceAsProvided : Evidence := .unknown
  assessmentDateCode : Nat := 20260101
  deriving Repr

def priorAgreementRule (f : Facts) : Branch String :=
  ⟨"prior-exclusion-prohibited", [priorSource], f.subject,
    "Die Ersatzpflicht darf im Voraus nicht ausgeschlossen oder beschränkt werden (§ 14 Satz 1 ProdHaftG)",
    fact priorSource "Die Vereinbarung schließt oder beschränkt die Ersatzpflicht im Voraus" f.priorExclusionAgreement, none⟩

def voidAgreementRule (f : Facts) : Branch String :=
  ⟨"conflicting-agreement-void", [voidSource, priorSource], f.subject,
    "Entgegenstehende Vereinbarungen sind nichtig (§ 14 Satz 2 ProdHaftG)",
    .all [fact priorSource "Die Vereinbarung schließt oder beschränkt die Ersatzpflicht im Voraus" f.priorExclusionAgreement,
      fact voidSource "Die Vereinbarung steht § 14 ProdHaftG entgegen" f.priorExclusionAgreement], none⟩

def medicinalExclusionRule (f : Facts) : Branch String :=
  ⟨"medicinal-excluded", [medicinalSource], f.subject,
    "ProdHaftG-Vorschriften sind nicht anzuwenden (Arzneimittel, § 15 Abs. 1 ProdHaftG)",
    .all [fact medicinalSource "Das Arzneimittel ist zum Gebrauch bei Menschen bestimmt" f.drugForHumans,
      fact medicinalSource "Das Arzneimittel wurde im Geltungsbereich des Arzneimittelgesetzes an den Verbraucher abgegeben" f.drugSuppliedToConsumerInScope,
      fact medicinalSource "Das Arzneimittel unterliegt der Zulassungspflicht oder ist durch Rechtsverordnung befreit" f.drugApprovalRequiredOrExempt,
      fact medicinalSource "Jemand wurde infolge der Anwendung getötet oder an Körper oder Gesundheit verletzt" f.personKilledOrInjuredByDrug], none⟩

def medicinalAppliesRule (f : Facts) : Branch String :=
  ⟨"medicinal-not-established", [medicinalSource], f.subject,
    "Der Arzneimittelausschluss des § 15 Abs. 1 ist nicht festgestellt",
    .deny (.all [fact medicinalSource "Das Arzneimittel ist zum Gebrauch bei Menschen bestimmt" f.drugForHumans,
      fact medicinalSource "Das Arzneimittel wurde im Geltungsbereich des Arzneimittelgesetzes an den Verbraucher abgegeben" f.drugSuppliedToConsumerInScope,
      fact medicinalSource "Das Arzneimittel unterliegt der Zulassungspflicht oder ist durch Rechtsverordnung befreit" f.drugApprovalRequiredOrExempt,
      fact medicinalSource "Jemand wurde infolge der Anwendung getötet oder an Körper oder Gesundheit verletzt" f.personKilledOrInjuredByDrug]), none⟩

def otherLiabilityRule (f : Facts) : Branch String :=
  ⟨"other-liability-preserved", [otherLiabilitySource], f.subject,
    "Haftung aufgrund anderer Vorschriften bleibt unberührt (§ 15 Abs. 2 ProdHaftG)",
    fact otherLiabilitySource "Es besteht eine Haftung aufgrund anderer Vorschriften" f.otherStatuteLiabilityBasis, none⟩

def preCommencementRule (f : Facts) : Branch String :=
  ⟨"pre-commencement-excluded", [transitionSource], f.subject,
    "Gesetz nicht anwendbar auf Produkte, die vor seinem Inkrafttreten in Verkehr gebracht wurden (§ 16 ProdHaftG)",
    .check "Das Produkt wurde vor dem Inkrafttreten in Verkehr gebracht" (f.marketedTick < f.commencementTick), none⟩

def postCommencementRule (f : Facts) : Branch String :=
  ⟨"post-commencement-applicable", [transitionSource], f.subject,
    "Das Produkt wurde nicht vor Inkrafttreten in Verkehr gebracht; § 16 steht der Anwendung nicht entgegen",
    .check "Das Produkt wurde nicht vor dem Inkrafttreten in Verkehr gebracht" (f.commencementTick <= f.marketedTick), none⟩

def ordinanceRule (f : Facts) : Branch String :=
  ⟨"ordinance-power", [ordinanceSource], f.subject,
    "Das Bundesjustizministerium ist ermächtigt, die Beträge der §§ 10, 11 zu ändern oder das Außerkrafttreten des § 10 anzuordnen, soweit eine EG-Richtlinie dies erfordert (§ 17 ProdHaftG)",
    fact ordinanceSource "Die Änderung ist zur Umsetzung der bezeichneten EG-Richtlinie erforderlich" f.directiveImplementationRequired, none⟩

def berlinRule (f : Facts) : Branch String :=
  ⟨"berlin-application", [berlinSource], f.subject,
    "Das Gesetz gilt nach Maßgabe des § 13 Abs. 1 Dritten Überleitungsgesetzes auch in Berlin (§ 18 Satz 1 ProdHaftG)",
    fact berlinSource "Die Maßgabe des § 13 Abs. 1 des Dritten Überleitungsgesetzes ist festgestellt" f.berlinStatuteAsProvided, none⟩

def berlinOrdinanceRule (f : Facts) : Branch String :=
  ⟨"berlin-ordinances", [berlinOrdinanceSource], f.subject,
    "Rechtsverordnungen gelten nach Maßgabe des § 14 Dritten Überleitungsgesetzes auch in Berlin (§ 18 Satz 2 ProdHaftG)",
    fact berlinOrdinanceSource "Die Maßgabe des § 14 des Dritten Überleitungsgesetzes ist festgestellt" f.berlinOrdinanceAsProvided, none⟩

def beforeRepealRule (f : Facts) : Branch String :=
  ⟨"before-repeal", [repealSource], f.subject,
    "Das Gesetz ist an diesem Datum (YYYYMMDD) noch nicht außer Kraft getreten (§ 19 ProdHaftG: 9.12.2026)",
    .check "Der Bewertungszeitpunkt liegt vor dem 9.12.2026" (f.assessmentDateCode < repealDateCode), none⟩

def repealedRule (f : Facts) : Branch String :=
  ⟨"repealed", [repealSource], f.subject,
    "Das Gesetz tritt am 9.12.2026 außer Kraft (§ 19 ProdHaftG)",
    .check "Der Bewertungszeitpunkt liegt am oder nach dem 9.12.2026" (repealDateCode <= f.assessmentDateCode), none⟩

def branches (f : Facts) : List (Branch String) :=
  [priorAgreementRule f, voidAgreementRule f, medicinalExclusionRule f, medicinalAppliesRule f,
    otherLiabilityRule f, preCommencementRule f, postCommencementRule f, ordinanceRule f,
    berlinRule f, berlinOrdinanceRule f, beforeRepealRule f, repealedRule f]

namespace Examples

def base : Facts := {
  priorExclusionAgreement := .no, drugForHumans := .no, drugSuppliedToConsumerInScope := .no,
  drugApprovalRequiredOrExempt := .no, personKilledOrInjuredByDrug := .no,
  otherStatuteLiabilityBasis := .no, marketedTick := 2000, commencementTick := 1990,
  directiveImplementationRequired := .no, berlinStatuteAsProvided := .no,
  berlinOrdinanceAsProvided := .no, assessmentDateCode := 20260101 }

theorem prior_agreements_void :
    (priorAgreementRule { base with priorExclusionAgreement := .yes }).supported ∧
    (voidAgreementRule { base with priorExclusionAgreement := .yes }).supported ∧
    (voidAgreementRule base).supported = false := by decide

theorem medicinal_exclusion_and_other_liability :
    (medicinalExclusionRule { base with drugForHumans := .yes, drugSuppliedToConsumerInScope := .yes, drugApprovalRequiredOrExempt := .yes, personKilledOrInjuredByDrug := .yes }).supported ∧
    (medicinalAppliesRule base).supported ∧
    (otherLiabilityRule { base with otherStatuteLiabilityBasis := .yes }).supported := by decide

theorem transition_before_commencement :
    (preCommencementRule { base with marketedTick := 1989, commencementTick := 1990 }).supported ∧
    (postCommencementRule { base with marketedTick := 2000, commencementTick := 1990 }).supported ∧
    (preCommencementRule { base with marketedTick := 2000, commencementTick := 1990 }).supported = false := by decide

theorem ordinance_and_berlin :
    (ordinanceRule { base with directiveImplementationRequired := .yes }).supported ∧
    (berlinRule { base with berlinStatuteAsProvided := .yes }).supported ∧
    (berlinOrdinanceRule { base with berlinOrdinanceAsProvided := .yes }).supported := by decide

theorem repeal_on_9_december_2026 :
    (beforeRepealRule { base with assessmentDateCode := 20261208 }).supported ∧
    (repealedRule { base with assessmentDateCode := 20261209 }).supported ∧
    (beforeRepealRule { base with assessmentDateCode := 20261209 }).supported = false := by decide

private def demo (id description : String) (f : Facts) : PackageCase :=
  ⟨"prodhaftg-" ++ id, description, branches f, none, [], []⟩

def cases : List PackageCase := [
  demo "14-prior-agreement" "Eine Klausel schließt die ProdHaftG-Ersatzpflicht im Voraus aus." { base with priorExclusionAgreement := .yes },
  demo "14-no-agreement" "Keine entgegenstehende Vereinbarung ist festgestellt." base,
  demo "15-medicinal-excluded" "Humanarzneimittel im Arzneimittelgesetz-Bereich mit Zulassung; Person verletzt." { base with drugForHumans := .yes, drugSuppliedToConsumerInScope := .yes, drugApprovalRequiredOrExempt := .yes, personKilledOrInjuredByDrug := .yes },
  demo "15-ordinary-product" "Kein Humanarzneimittel; der Ausschluss des § 15 Abs. 1 ist nicht festgestellt." base,
  demo "15-other-liability" "Eine Haftung aus anderen Vorschriften ist festgestellt." { base with otherStatuteLiabilityBasis := .yes },
  demo "16-pre-commencement" "Das Produkt kam vor Inkrafttreten in Verkehr (synthetische Ticks)." { base with marketedTick := 1989, commencementTick := 1990 },
  demo "16-post-commencement" "Das Produkt kam nach Inkrafttreten in Verkehr." { base with marketedTick := 2000, commencementTick := 1990 },
  demo "17-directive-required" "Die bezeichnete EG-Richtlinie erfordert eine Betragsänderung." { base with directiveImplementationRequired := .yes },
  demo "18-berlin" "Die Maßgaben des Dritten Überleitungsgesetzes sind festgestellt." { base with berlinStatuteAsProvided := .yes, berlinOrdinanceAsProvided := .yes },
  demo "19-before-repeal" "Bewertung am 8.12.2026 (Datumscode)." { base with assessmentDateCode := 20261208 },
  demo "19-repeal-date" "Bewertung am 9.12.2026 (Datumscode)." { base with assessmentDateCode := 20261209 }
]

end Examples

def package : Package :=
  ⟨"scope-and-transitions", "Anwendungsbereich, Übergang und Außerkrafttreten nach §§ 14–19 ProdHaftG", Examples.cases⟩

end GermanLegalLean.ProdHaftG.ScopeAndTransitions
