import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.ProdHaftG.LimitationPeriods

open BGB (Branch Package PackageCase)

abbrev limitationSource := "prodhaftg.12.1.three-years-from-knowledge"
abbrev suspensionSource := "prodhaftg.12.2.negotiations-suspend"
abbrev bgbLimitationSource := "prodhaftg.12.3.other-bgb-limitation-rules"
abbrev expirySource := "prodhaftg.13.1.extinguished-after-ten-years"
abbrev litigationSource := "prodhaftg.13.1.litigation-or-dunning-pending"
abbrev titleSource := "prodhaftg.13.2.final-title-claims-exempt"
abbrev settlementSource := "prodhaftg.13.2.settlement-or-acknowledgement-exempt"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

/-- Zeitpunkte als Jahres-Ticks (natürliche Zahlen). Die kalendermäßige
    Berechnung nach §§ 187, 188 BGB wird nicht nachgebildet. -/
structure Facts where
  claimant : String := "Ersatzberechtigte Person"
  knowledgeTick : Nat := 2020
  claimTick : Nat := 2021
  marketingTick : Nat := 2020
  knowledgeOfDamageDefectPerson : Evidence := .unknown
  negotiationsPending : Evidence := .unknown
  negotiationsContinuationRefused : Evidence := .unknown
  litigationOrDunningPending : Evidence := .unknown
  finalOrEnforcementTitle : Evidence := .unknown
  settlementOrAcknowledged : Evidence := .unknown
  deriving Repr

def withinThreeYears (f : Facts) : Bool := f.claimTick <= f.knowledgeTick + 3

def afterThreeYears (f : Facts) : Bool := f.knowledgeTick + 3 < f.claimTick

def withinTenYears (f : Facts) : Bool := f.marketingTick <= f.claimTick && f.claimTick <= f.marketingTick + 10

def afterTenYears (f : Facts) : Bool := f.marketingTick + 10 < f.claimTick

def knowledgeGuard (f : Facts) : Guard :=
  fact limitationSource "Kenntnis oder Kennenmüssen von Schaden, Fehler und Ersatzpflichtigem" f.knowledgeOfDamageDefectPerson

def withinLimitationRule (f : Facts) : Branch String :=
  ⟨"within-three-years", [limitationSource], f.claimant,
    "Anspruch noch nicht verjährt: höchstens drei Jahres-Ticks ab Kenntnis (§ 12 Abs. 1 ProdHaftG)",
    .all [knowledgeGuard f, .check "Der Anspruch wird höchstens drei Jahres-Ticks nach der Kenntnis geltend gemacht" (withinThreeYears f)], none⟩

def barredRule (f : Facts) : Branch String :=
  ⟨"barred", [limitationSource, suspensionSource], f.claimant,
    "Anspruch nach drei Jahren ab Kenntnis verjährt, ohne schwebende Verhandlungen (§ 12 Abs. 1, 2 ProdHaftG)",
    .all [knowledgeGuard f,
      .check "Der Anspruch wird mehr als drei Jahres-Ticks nach der Kenntnis geltend gemacht" (afterThreeYears f),
      .deny (fact suspensionSource "Zwischen den Parteien schweben Verhandlungen über den Schadensersatz" f.negotiationsPending)], none⟩

def suspensionRule (f : Facts) : Branch String :=
  ⟨"negotiations-suspend", [suspensionSource], f.claimant,
    "Verjährung ist gehemmt, bis die Fortsetzung der Verhandlungen verweigert wird (§ 12 Abs. 2 ProdHaftG)",
    .all [fact suspensionSource "Zwischen den Parteien schweben Verhandlungen über den Schadensersatz" f.negotiationsPending,
      .deny (fact suspensionSource "Die Fortsetzung der Verhandlungen wurde verweigert" f.negotiationsContinuationRefused)], none⟩

def withinExpiryRule (f : Facts) : Branch String :=
  ⟨"within-ten-years", [expirySource], f.claimant,
    "Anspruch noch nicht erloschen: höchstens zehn Jahres-Ticks ab Inverkehrbringen (§ 13 Abs. 1 Satz 1 ProdHaftG)",
    .check "Der Anspruch wird höchstens zehn Jahres-Ticks nach dem Inverkehrbringen geltend gemacht" (withinTenYears f), none⟩

def extinguishedRule (f : Facts) : Branch String :=
  ⟨"extinguished", [expirySource, litigationSource, titleSource, settlementSource], f.claimant,
    "Anspruch zehn Jahre nach Inverkehrbringen erloschen, ohne Ausnahme (§ 13 Abs. 1, 2 ProdHaftG)",
    .all [.check "Der Anspruch wird mehr als zehn Jahres-Ticks nach dem Inverkehrbringen geltend gemacht" (afterTenYears f),
      .deny (fact litigationSource "Über den Anspruch ist ein Rechtsstreit oder Mahnverfahren anhängig" f.litigationOrDunningPending),
      .deny (fact titleSource "Der Anspruch ist rechtskräftig festgestellt oder beruht auf einem Vollstreckungstitel" f.finalOrEnforcementTitle),
      .deny (fact settlementSource "Der Anspruch ist Gegenstand eines Vergleichs oder wurde anerkannt" f.settlementOrAcknowledged)], none⟩

def litigationExceptionRule (f : Facts) : Branch String :=
  ⟨"litigation-exception", [litigationSource, expirySource], f.claimant,
    "Zehn-Jahres-Erlöschen gilt nicht bei anhängigem Rechtsstreit oder Mahnverfahren (§ 13 Abs. 1 Satz 2 ProdHaftG)",
    .all [.check "Der Anspruch wird mehr als zehn Jahres-Ticks nach dem Inverkehrbringen geltend gemacht" (afterTenYears f),
      fact litigationSource "Über den Anspruch ist ein Rechtsstreit oder Mahnverfahren anhängig" f.litigationOrDunningPending], none⟩

def titleExceptionRule (f : Facts) : Branch String :=
  ⟨"title-exception", [titleSource, expirySource], f.claimant,
    "Zehn-Jahres-Erlöschen gilt nicht für titulierte Ansprüche (§ 13 Abs. 2 Satz 1 ProdHaftG)",
    .all [.check "Der Anspruch wird mehr als zehn Jahres-Ticks nach dem Inverkehrbringen geltend gemacht" (afterTenYears f),
      fact titleSource "Der Anspruch ist rechtskräftig festgestellt oder beruht auf einem Vollstreckungstitel" f.finalOrEnforcementTitle], none⟩

def settlementExceptionRule (f : Facts) : Branch String :=
  ⟨"settlement-exception", [settlementSource, expirySource], f.claimant,
    "Zehn-Jahres-Erlöschen gilt nicht bei Vergleich oder Anerkennung (§ 13 Abs. 2 Satz 2 ProdHaftG)",
    .all [.check "Der Anspruch wird mehr als zehn Jahres-Ticks nach dem Inverkehrbringen geltend gemacht" (afterTenYears f),
      fact settlementSource "Der Anspruch ist Gegenstand eines Vergleichs oder wurde anerkannt" f.settlementOrAcknowledged], none⟩

def branches (f : Facts) : List (Branch String) :=
  [withinLimitationRule f, barredRule f, suspensionRule f, withinExpiryRule f,
    extinguishedRule f, litigationExceptionRule f, titleExceptionRule f, settlementExceptionRule f]

namespace Examples

def base : Facts := {
  knowledgeOfDamageDefectPerson := .yes, negotiationsPending := .no,
  negotiationsContinuationRefused := .no, litigationOrDunningPending := .no,
  finalOrEnforcementTitle := .no, settlementOrAcknowledged := .no }

theorem three_year_limitation :
    withinThreeYears { base with knowledgeTick := 2020, claimTick := 2023 } ∧
    ¬ withinThreeYears { base with knowledgeTick := 2020, claimTick := 2024 } ∧
    (withinLimitationRule { base with knowledgeTick := 2020, claimTick := 2022 }).supported ∧
    (barredRule { base with knowledgeTick := 2020, claimTick := 2024 }).supported ∧
    (withinLimitationRule { base with knowledgeTick := 2020, claimTick := 2024 }).supported = false := by decide

theorem negotiations_suspend :
    (suspensionRule { base with negotiationsPending := .yes, negotiationsContinuationRefused := .no }).supported ∧
    (suspensionRule { base with negotiationsPending := .yes, negotiationsContinuationRefused := .yes }).supported = false ∧
    (barredRule { base with knowledgeTick := 2020, claimTick := 2026, negotiationsPending := .yes, negotiationsContinuationRefused := .no }).supported = false := by decide

theorem ten_year_extinction_and_exceptions :
    withinTenYears { base with marketingTick := 2020, claimTick := 2030 } ∧
    (extinguishedRule { base with marketingTick := 2020, claimTick := 2031 }).supported ∧
    (litigationExceptionRule { base with marketingTick := 2020, claimTick := 2031, litigationOrDunningPending := .yes }).supported ∧
    (titleExceptionRule { base with marketingTick := 2020, claimTick := 2031, finalOrEnforcementTitle := .yes }).supported ∧
    (settlementExceptionRule { base with marketingTick := 2020, claimTick := 2031, settlementOrAcknowledged := .yes }).supported ∧
    (extinguishedRule { base with marketingTick := 2020, claimTick := 2031, litigationOrDunningPending := .yes }).supported = false := by decide

private def demo (id description : String) (f : Facts) : PackageCase :=
  ⟨"prodhaftg-" ++ id, description, branches f, none, [], []⟩

def cases : List PackageCase := [
  demo "12-within-three-years" "Anspruch zwei Jahre nach Kenntnis geltend gemacht." { base with knowledgeTick := 2020, claimTick := 2022 },
  demo "12-boundary-three-years" "Anspruch genau drei Jahres-Ticks nach Kenntnis (Modellgrenze)." { base with knowledgeTick := 2020, claimTick := 2023 },
  demo "12-after-three-years" "Anspruch vier Jahre nach Kenntnis, keine Verhandlungen." { base with knowledgeTick := 2020, claimTick := 2024 },
  demo "12-negotiations-pending" "Verhandlungen schweben und wurden nicht verweigert." { base with knowledgeTick := 2020, claimTick := 2026, negotiationsPending := .yes, negotiationsContinuationRefused := .no },
  demo "12-negotiations-refused" "Die Fortsetzung der Verhandlungen wurde verweigert; die Wiederaufnahme der Frist wird nicht nachgerechnet." { base with knowledgeTick := 2020, claimTick := 2026, negotiationsPending := .yes, negotiationsContinuationRefused := .yes },
  demo "13-within-ten-years" "Anspruch neun Jahre nach Inverkehrbringen." { base with marketingTick := 2020, claimTick := 2029 },
  demo "13-after-ten-years" "Anspruch elf Jahre nach Inverkehrbringen ohne Ausnahme." { base with marketingTick := 2020, claimTick := 2031 },
  demo "13-litigation-pending" "Elf Jahre nach Inverkehrbringen, aber Rechtsstreit anhängig." { base with marketingTick := 2020, claimTick := 2031, litigationOrDunningPending := .yes },
  demo "13-title" "Elf Jahre nach Inverkehrbringen, aber Anspruch ist tituliert." { base with marketingTick := 2020, claimTick := 2031, finalOrEnforcementTitle := .yes },
  demo "13-settlement" "Elf Jahre nach Inverkehrbringen, aber Anspruch wurde anerkannt." { base with marketingTick := 2020, claimTick := 2031, settlementOrAcknowledged := .yes },
  demo "12-knowledge-open" "Die Kenntnis von Schaden, Fehler und Ersatzpflichtigem ist offen." { base with knowledgeOfDamageDefectPerson := .unknown, knowledgeTick := 2020, claimTick := 2022 }
]

end Examples

def package : Package :=
  ⟨"limitation-periods", "Verjährung und Erlöschen nach §§ 12, 13 ProdHaftG", Examples.cases⟩

end GermanLegalLean.ProdHaftG.LimitationPeriods
