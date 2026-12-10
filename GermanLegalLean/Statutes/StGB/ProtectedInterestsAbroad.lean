import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.StGB.ProtectedInterestsAbroad

open BGB (Branch Package PackageCase)

abbrev domesticSource := "stgb.5.1.abroad-regardless-of-place-law"
abbrev highTreasonSource := "stgb.5.1.2.high-treason"
abbrev sexualSource := "stgb.5.1.8.sexual-offences-german-or-domestic-livelihood"
abbrev perjurySource := "stgb.5.1.10.false-oaths-in-german-proceedings"
abbrev organSource := "stgb.5.1.17.organ-and-tissue-trade-german-offender"
abbrev internationalSource := "stgb.6.1.abroad-regardless-of-place-law"
abbrev traffickingSource := "stgb.6.1.4.human-trafficking"
abbrev subsidySource := "stgb.6.1.8.subsidy-fraud"

structure AbroadAct where
  actor : String
  committedAbroad : Evidence := .yes
  /-- § 5 Nr. 2: Hochverrat (§§ 81 bis 83). -/
  highTreason : Evidence := .no
  /-- § 5 Nr. 8: Straftat nach § 174 Abs. 1, 2, 4, §§ 176 bis 178, § 182. -/
  sexualOffence : Evidence := .no
  /-- § 5 Nr. 10: Aussagedelikt (§§ 153 bis 156). -/
  perjuryOffence : Evidence := .no
  /-- Das Verfahren ist bei einem deutschen Gericht oder einer deutschen Stelle anhängig. -/
  proceedingPendingInGermany : Evidence := .no
  /-- § 5 Nr. 17: Organ- und Gewebehandel (§ 18 TPG). -/
  organTrade : Evidence := .no
  /-- Der Täter war zur Zeit der Tat Deutscher. -/
  germanAtAct : Evidence := .no
  /-- Der Täter hat seine Lebensgrundlage im Inland. -/
  livelihoodInGermany : Evidence := .no
  /-- Eine andere Nummer des § 5, Mitgliedschaft im Katalog als Eingabe. -/
  otherListedIn5 : Evidence := .no
  /-- Die besondere Voraussetzung dieser anderen Nummer des § 5 ist erfüllt. -/
  otherConditionIn5Met : Evidence := .no
  /-- § 6 Nr. 4: Menschenhandel (§ 232). -/
  humanTrafficking : Evidence := .no
  /-- § 6 Nr. 8: Subventionsbetrug (§ 264). -/
  subsidyFraud : Evidence := .no
  /-- § 6 Nr. 2, 3, 5 bis 7, 9: andere Nummer des § 6, Mitgliedschaft als Eingabe. -/
  otherListedIn6 : Evidence := .no
  deriving Repr

def AbroadAct.abroad (a : AbroadAct) (source : String) : Guard :=
  .fact "Die Tat ist im Ausland begangen" a.committedAbroad [source]

def AbroadAct.germanOrDomestic (a : AbroadAct) (source : String) : Guard := .any [
  .fact "Der Täter war zur Zeit der Tat Deutscher" a.germanAtAct [source],
  .fact "Der Täter hat seine Lebensgrundlage im Inland" a.livelihoodInGermany [source]]

def AbroadAct.nr2 (a : AbroadAct) : Guard := .all [
  a.abroad highTreasonSource,
  .fact "Die Tat ist Hochverrat (§§ 81 bis 83)" a.highTreason [highTreasonSource]]

def AbroadAct.nr8 (a : AbroadAct) : Guard := .all [
  a.abroad sexualSource,
  .fact "Die Tat ist eine Straftat gegen die sexuelle Selbstbestimmung nach der Aufzählung der Nummer 8" a.sexualOffence [sexualSource],
  a.germanOrDomestic sexualSource]

def AbroadAct.nr10 (a : AbroadAct) : Guard := .all [
  a.abroad perjurySource,
  .fact "Die Tat ist ein Aussagedelikt (§§ 153 bis 156)" a.perjuryOffence [perjurySource],
  .fact "Das Verfahren ist bei einem deutschen Gericht oder einer deutschen Stelle anhängig" a.proceedingPendingInGermany [perjurySource]]

def AbroadAct.nr17 (a : AbroadAct) : Guard := .all [
  a.abroad organSource,
  .fact "Die Tat ist Organ- und Gewebehandel (§ 18 TPG)" a.organTrade [organSource],
  .fact "Der Täter war zur Zeit der Tat Deutscher" a.germanAtAct [organSource]]

def AbroadAct.otherNr5 (a : AbroadAct) : Guard := .all [
  a.abroad domesticSource,
  .fact "Die Tat steht in einer anderen Nummer des § 5" a.otherListedIn5 [domesticSource],
  .fact "Die besondere Voraussetzung dieser Nummer ist erfüllt" a.otherConditionIn5Met [domesticSource]]

def AbroadAct.section5 (a : AbroadAct) : Guard := .any [a.nr2, a.nr8, a.nr10, a.nr17, a.otherNr5]

def AbroadAct.nr4of6 (a : AbroadAct) : Guard := .all [
  a.abroad traffickingSource,
  .fact "Die Tat ist Menschenhandel (§ 232)" a.humanTrafficking [traffickingSource]]

def AbroadAct.nr8of6 (a : AbroadAct) : Guard := .all [
  a.abroad subsidySource,
  .fact "Die Tat ist Subventionsbetrug (§ 264)" a.subsidyFraud [subsidySource]]

def AbroadAct.otherNr6 (a : AbroadAct) : Guard := .all [
  a.abroad internationalSource,
  .fact "Die Tat steht in einer anderen Nummer des § 6" a.otherListedIn6 [internationalSource]]

def AbroadAct.section6 (a : AbroadAct) : Guard := .any [a.nr4of6, a.nr8of6, a.otherNr6]

def AbroadAct.findings (a : AbroadAct) : List (Branch String) :=
  let f := fun (id : String) (srcs : List String) (text : String) (g : Guard) =>
    (⟨id, srcs, a.actor, text, g, none⟩ : Branch String)
  [f "stgb-5-2" [domesticSource, highTreasonSource] "Das deutsche Strafrecht gilt für den Hochverrat im Ausland" a.nr2,
   f "stgb-5-8" [domesticSource, sexualSource] "Das deutsche Strafrecht gilt für die Sexualstraftat im Ausland durch Deutsche oder Täter mit inländischer Lebensgrundlage" a.nr8,
   f "stgb-5-10" [domesticSource, perjurySource] "Das deutsche Strafrecht gilt für das Aussagedelikt im Ausland in einem deutschen Verfahren" a.nr10,
   f "stgb-5-17" [domesticSource, organSource] "Das deutsche Strafrecht gilt für den Organhandel im Ausland durch einen Deutschen" a.nr17,
   f "stgb-5-other" [domesticSource] "Das deutsche Strafrecht gilt für die Auslandstat nach einer anderen Nummer des § 5" a.otherNr5,
   f "stgb-6-4" [internationalSource, traffickingSource] "Das deutsche Strafrecht gilt für den Menschenhandel im Ausland" a.nr4of6,
   f "stgb-6-8" [internationalSource, subsidySource] "Das deutsche Strafrecht gilt für den Subventionsbetrug im Ausland" a.nr8of6,
   f "stgb-6-other" [internationalSource] "Das deutsche Strafrecht gilt für die Auslandstat nach einer anderen Nummer des § 6" a.otherNr6]

namespace Examples

def highTreasonAbroad : AbroadAct := { actor := "Ausländer in Frankreich", highTreason := .yes }

theorem catalogue_offence_applies_regardless_of_nationality_and_place_law :
    highTreasonAbroad.section5.established ∧
    ({ highTreasonAbroad with germanAtAct := .no, livelihoodInGermany := .no } : AbroadAct).section5.established := by decide

def sexualAbroad : AbroadAct := { actor := "Deutscher in Thailand", sexualOffence := .yes, germanAtAct := .yes }

theorem sexual_offence_needs_german_or_domestic_livelihood :
    sexualAbroad.section5.established ∧
    ({ sexualAbroad with germanAtAct := .no, livelihoodInGermany := .yes } : AbroadAct).section5.established ∧
    ({ sexualAbroad with germanAtAct := .no, livelihoodInGermany := .no } : AbroadAct).section5.established false := by decide

def organAbroad : AbroadAct := { actor := "Deutscher in Indien", organTrade := .yes, germanAtAct := .yes }

theorem organ_trade_needs_german_offender_not_just_livelihood :
    organAbroad.section5.established ∧
    ({ organAbroad with germanAtAct := .no, livelihoodInGermany := .yes } : AbroadAct).section5.established false := by decide

def perjuryAbroad : AbroadAct := { actor := "Zeuge im Ausland", perjuryOffence := .yes, proceedingPendingInGermany := .yes }

theorem false_oath_needs_proceeding_pending_in_germany :
    perjuryAbroad.section5.established ∧
    ({ perjuryAbroad with proceedingPendingInGermany := .no } : AbroadAct).section5.established false := by decide

def traffickingAbroad : AbroadAct := { actor := "Täter in Rumänien", humanTrafficking := .yes }

theorem section_6_has_no_nationality_condition_and_is_separate_from_section_5 :
    traffickingAbroad.section6.established ∧ ¬ traffickingAbroad.section5.established ∧
    ({ traffickingAbroad with germanAtAct := .no } : AbroadAct).section6.established := by decide

theorem domestic_acts_and_unlisted_offences_are_not_governed_by_sections_5_and_6 :
    ({ highTreasonAbroad with committedAbroad := .no } : AbroadAct).section5.established false ∧
    ({ traffickingAbroad with committedAbroad := .no } : AbroadAct).section6.established false ∧
    ¬ ({ actor := "Unbekannte Tat im Ausland" } : AbroadAct).section5.established ∧
    ¬ ({ actor := "Unbekannte Tat im Ausland" } : AbroadAct).section6.established := by decide

private def demo (id description : String) (a : AbroadAct) : PackageCase :=
  ⟨"stgb-" ++ id, description, a.findings, none, [],
    ["Tatort, Katalogtat, Staatsangehörigkeit, Lebensgrundlage und besondere Voraussetzungen sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "5-2-foreigner" "Ein Ausländer begeht im Ausland Hochverrat; die Staatsangehörigkeit spielt keine Rolle." highTreasonAbroad,
  demo "5-8-german" "Ein Deutscher begeht im Ausland eine Sexualstraftat nach Nummer 8." sexualAbroad,
  demo "5-8-livelihood" "Ein Ausländer mit Lebensgrundlage im Inland begeht die Tat." { sexualAbroad with germanAtAct := .no, livelihoodInGermany := .yes },
  demo "5-8-foreigner-abroad" "Ein Ausländer ohne inländische Lebensgrundlage begeht die Tat; § 7 bleibt zu prüfen." { sexualAbroad with germanAtAct := .no },
  demo "5-10-pending" "Falschaussage im Ausland in einem in Deutschland anhängigen Verfahren." perjuryAbroad,
  demo "5-10-foreign-proceeding" "Falschaussage in einem ausländischen Verfahren; § 5 Nr. 10 greift nicht." { perjuryAbroad with proceedingPendingInGermany := .no },
  demo "5-17-german" "Ein Deutscher betreibt im Ausland Organhandel." organAbroad,
  demo "5-17-livelihood-only" "Ein Ausländer mit inländischer Lebensgrundlage betreibt Organhandel; Nummer 17 verlangt einen Deutschen." { organAbroad with germanAtAct := .no, livelihoodInGermany := .yes },
  demo "5-other" "Eine andere Nummer des § 5 mit erfüllter Zusatzvoraussetzung." { actor := "Täter im Ausland", otherListedIn5 := .yes, otherConditionIn5Met := .yes },
  demo "5-other-condition-missing" "Eine andere Nummer des § 5, aber die Zusatzvoraussetzung fehlt." { actor := "Täter im Ausland", otherListedIn5 := .yes, otherConditionIn5Met := .no },
  demo "5-domestic" "Hochverrat im Inland; § 3 ist einschlägig." { highTreasonAbroad with committedAbroad := .no },
  demo "6-4-trafficking" "Menschenhandel im Ausland durch einen Ausländer." traffickingAbroad,
  demo "6-8-subsidy" "Subventionsbetrug im Ausland." { actor := "Täter im Ausland", subsidyFraud := .yes },
  demo "6-other" "Eine andere Nummer des § 6, etwa Geldfälschung." { actor := "Täter im Ausland", otherListedIn6 := .yes },
  demo "6-unlisted" "Eine nicht aufgeführte Tat im Ausland; es bleibt bei § 7." { actor := "Täter im Ausland" }
]

end Examples

def package : Package := ⟨"protected-interests-abroad","Auslandstaten gegen inländische und international geschützte Rechtsgüter nach §§ 5, 6 StGB",Examples.cases⟩

end GermanLegalLean.StGB.ProtectedInterestsAbroad
