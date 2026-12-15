import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.Insolvency

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev introSource := "stgb.283.1.1.bankruptcy-in-crisis"
abbrev nr1Source := "stgb.283.1.1.1.conceal-assets"
abbrev nr2Source := "stgb.283.1.1.2.speculation-and-waste"
abbrev nr3Source := "stgb.283.1.1.3.credit-goods-below-value"
abbrev nr4Source := "stgb.283.1.1.4.feign-rights"
abbrev nr5Source := "stgb.283.1.1.5.bookkeeping"
abbrev nr6Source := "stgb.283.1.1.6.records-destroyed"
abbrev nr7aSource := "stgb.283.1.1.7.a.defective-balance-sheet"
abbrev nr7bSource := "stgb.283.1.1.7.b.balance-sheet-late"
abbrev nr8Source := "stgb.283.1.1.8.other-gross-reduction"
abbrev causeSource := "stgb.283.2.1.causing-the-crisis"
abbrev attemptSource := "stgb.283.3.1.attempt"
abbrev unawareSource := "stgb.283.4.1.1.negligent-ignorance-of-crisis"
abbrev recklessSource := "stgb.283.4.1.2.reckless-causing-of-crisis"
abbrev negligentUnawareSource := "stgb.283.5.1.1.negligent-act-and-ignorance"
abbrev negligentCauseSource := "stgb.283.5.1.2.negligent-act-reckless-causing"
abbrev condSource := "stgb.283.6.1.objective-condition"
abbrev severeSource := "stgb.283a.1.especially-severe-case-range"
abbrev regularSource := "stgb.283a.2.regular-examples"
abbrev gainSource := "stgb.283a.2.1.gain-seeking"
abbrev manySource := "stgb.283a.2.2.endangering-many"
abbrev bkIntroSource := "stgb.283b.1.1.bookkeeping-offence"
abbrev bk1Source := "stgb.283b.1.1.1.bookkeeping"
abbrev bk2Source := "stgb.283b.1.1.2.records-destroyed"
abbrev bk3aSource := "stgb.283b.1.1.3.a.defective-balance-sheet"
abbrev bk3bSource := "stgb.283b.1.1.3.b.balance-sheet-late"
abbrev bkNegligentSource := "stgb.283b.2.1.negligence"
abbrev bkCondSource := "stgb.283b.3.1.condition-applies"
abbrev favourSource := "stgb.283c.1.1.creditor-favouring"
abbrev favourAttemptSource := "stgb.283c.2.1.attempt"
abbrev favourCondSource := "stgb.283c.3.1.condition-applies"
abbrev thirdSource := "stgb.283d.1.1.helping-debtor-assets"
abbrev third1Source := "stgb.283d.1.1.1.threatened-insolvency"
abbrev third2Source := "stgb.283d.1.1.2.after-suspension-or-proceedings"
abbrev thirdAttemptSource := "stgb.283d.2.1.attempt"
abbrev thirdSevereSource := "stgb.283d.3.1.especially-severe-case-range"
abbrev thirdRegularSource := "stgb.283d.3.2.regular-examples"
abbrev thirdGainSource := "stgb.283d.3.2.1.gain-seeking"
abbrev thirdManySource := "stgb.283d.3.2.2.endangering-many"
abbrev thirdCondSource := "stgb.283d.4.1.condition-of-other"

/-- § 283 Abs. 1 bis 3: bis zu fünf Jahren oder Geldstrafe. -/
def basicRange : Range := { maxMonths := 60, fineMaxRates := some 360 }
/-- § 283 Abs. 4 und 5, § 283b Abs. 1, § 283c: bis zu zwei Jahren oder Geldstrafe. -/
def lesserRange : Range := { maxMonths := 24, fineMaxRates := some 360 }
/-- § 283b Abs. 2: bis zu einem Jahr oder Geldstrafe. -/
def negligentBookRange : Range := { maxMonths := 12, fineMaxRates := some 360 }
/-- § 283a, § 283d Abs. 3: sechs Monate bis zehn Jahre. -/
def severeRange : Range := { minMonths := 6, maxMonths := 120 }

/-- Handlungscodes: Nr. 1 bis 8 des § 283 Abs. 1; Nr. 7 Buchstabe a ist 7, Buchstabe b ist 71. -/
def nrTable : List (Nat × String × String) :=
  [(1, "1", nr1Source), (2, "2", nr2Source), (3, "3", nr3Source), (4, "4", nr4Source), (5, "5", nr5Source),
   (6, "6", nr6Source), (7, "7a", nr7aSource), (71, "7b", nr7bSource), (8, "8", nr8Source)]

/-- Die Buchführungsdelikte des § 283b entsprechen den Codes 5, 6, 7 und 71. -/
def bkTable : List (Nat × String × String) :=
  [(5, "1", bk1Source), (6, "2", bk2Source), (7, "3a", bk3aSource), (71, "3b", bk3bSource)]

/-- Fahrlässigkeit nach § 283 Abs. 5 reicht nur für Nr. 2, 5 und 7 (a und b). -/
def negligentCodes : List Nat := [2, 5, 7, 71]
/-- Fahrlässigkeit nach § 283b Abs. 2 reicht nur für Nr. 1 und 3. -/
def bkNegligentCodes : List Nat := [5, 7, 71]

structure Debtor where
  actor : String
  overindebted : Evidence := .no
  threatened : Evidence := .no
  insolvent : Evidence := .no
  /-- Verwirklichte (oder bei Versuch angesetzte) Handlungen nach den Codes von `nrTable`. -/
  acts : List Nat := []
  /-- Vorsatz hinsichtlich der Handlung. -/
  intent : Evidence := .yes
  /-- Der Täter kennt die Krise (Vorsatz hinsichtlich der Überschuldung oder Zahlungsunfähigkeit). -/
  crisisKnown : Evidence := .yes
  /-- Der Täter kennt die Krise fahrlässig nicht. -/
  unaware : Evidence := .no
  /-- Die Handlung führt Überschuldung oder Zahlungsunfähigkeit herbei (Abs. 2). -/
  crisisCaused : Evidence := .no
  crisisIntended : Evidence := .no
  causedRecklessly : Evidence := .no
  negligentAct : Evidence := .no
  attemptStarted : Evidence := .no
  completed : Bool := true
  /-- Abs. 6: Zahlungseinstellung, Eröffnung des Insolvenzverfahrens oder Abweisung mangels Masse. -/
  stopped : Evidence := .no
  opened : Evidence := .no
  dismissed : Evidence := .no
  regularExamples : List Nat := []
  regularEffectRebutted : Evidence := .no
  otherSevere : Evidence := .no
  deriving Repr

def Debtor.crisis (d : Debtor) (src : String) : Guard := .any [
  .fact "Überschuldung" d.overindebted [src],
  .fact "Drohende Zahlungsunfähigkeit" d.threatened [src],
  .fact "Eingetretene Zahlungsunfähigkeit" d.insolvent [src]]

def Debtor.condition (d : Debtor) (src : String) : Guard := .any [
  .fact "Der Täter hat seine Zahlungen eingestellt" d.stopped [src],
  .fact "Über das Vermögen ist das Insolvenzverfahren eröffnet" d.opened [src],
  .fact "Der Eröffnungsantrag ist mangels Masse abgewiesen" d.dismissed [src]]

def Debtor.act (d : Debtor) (n : Nat) : Guard :=
  .check s!"Die Handlung mit Code {n} ist vollendet verwirklicht" (d.acts.contains n && d.completed)

def Debtor.anyAct (d : Debtor) : Guard :=
  .check "Eine Handlung des § 283 Abs. 1 Nr. 1 bis 8 ist verwirklicht" (d.acts.any (fun n => nrTable.any (fun t => t.1 == n)))

def Debtor.listedAct (d : Debtor) (codes : List Nat) : Guard :=
  .check "Die Handlung gehört zu den Fällen, in denen Fahrlässigkeit genügt" (d.acts.any (fun n => codes.contains n))

def Debtor.abs1 (d : Debtor) (n : Nat) (src : String) : Guard := .all [
  .fact "Vorsatz hinsichtlich der Handlung" d.intent [src],
  d.crisis introSource,
  .fact "Der Täter kennt die Krise" d.crisisKnown [introSource],
  d.act n,
  d.condition condSource]

def Debtor.abs2 (d : Debtor) : Guard := .all [
  .fact "Vorsatz" d.intent [causeSource],
  d.anyAct,
  .fact "Die Handlung führt die Überschuldung oder Zahlungsunfähigkeit herbei" d.crisisCaused [causeSource],
  d.condition condSource]

def Debtor.abs3 (d : Debtor) : Guard := .all [
  .fact "Vorsatz" d.intent [attemptSource],
  d.anyAct,
  .any [.all [d.crisis attemptSource, .fact "Der Täter kennt die Krise" d.crisisKnown [attemptSource]],
        .fact "Der Täter will die Krise herbeiführen" d.crisisIntended [attemptSource]],
  .fact "Unmittelbares Ansetzen" d.attemptStarted [attemptSource],
  .check "Die Tat ist nicht vollendet" (!d.completed),
  d.condition condSource]

def Debtor.abs4Unaware (d : Debtor) : Guard := .all [
  .fact "Vorsatz hinsichtlich der Handlung" d.intent [unawareSource],
  d.anyAct,
  d.crisis unawareSource,
  .fact "Der Täter kennt die Krise fahrlässig nicht" d.unaware [unawareSource],
  d.condition condSource]

def Debtor.abs4Reckless (d : Debtor) : Guard := .all [
  .fact "Vorsatz hinsichtlich der Handlung" d.intent [recklessSource],
  d.anyAct,
  .fact "Die Handlung führt die Krise herbei" d.crisisCaused [recklessSource],
  .fact "Die Krise wird leichtfertig verursacht" d.causedRecklessly [recklessSource],
  d.condition condSource]

def Debtor.abs5Unaware (d : Debtor) : Guard := .all [
  .fact "Der Täter handelt hinsichtlich der Handlung fahrlässig" d.negligentAct [negligentUnawareSource],
  d.listedAct negligentCodes,
  d.crisis negligentUnawareSource,
  .any [.fact "Der Täter kennt die Krise fahrlässig nicht" d.unaware [negligentUnawareSource],
        .fact "Der Täter kennt die Krise" d.crisisKnown [negligentUnawareSource]],
  d.condition condSource]

def Debtor.abs5Reckless (d : Debtor) : Guard := .all [
  .fact "Der Täter handelt hinsichtlich der Handlung fahrlässig" d.negligentAct [negligentCauseSource],
  d.listedAct negligentCodes,
  .fact "Die Handlung führt die Krise herbei" d.crisisCaused [negligentCauseSource],
  .fact "Die Krise wird wenigstens leichtfertig verursacht" d.causedRecklessly [negligentCauseSource],
  d.condition condSource]

/-- Grundtatbestand des § 283 Abs. 1 bis 3, auf den § 283a verweist. -/
def Debtor.basic (d : Debtor) : Guard :=
  .any ((nrTable.map fun t => d.abs1 t.1 t.2.2) ++ [d.abs2, d.abs3])

def Debtor.example (d : Debtor) (n : Nat) (src : String) : Guard := .all [
  d.basic,
  .check s!"Das Regelbeispiel Nr. {n} ist verwirklicht" (d.regularExamples.contains n),
  .deny (.fact "Die Regelwirkung ist durch besondere Umstände widerlegt" d.regularEffectRebutted [src])]

def Debtor.severe (d : Debtor) : Guard := .all [
  d.basic,
  .any [d.example 1 gainSource, d.example 2 manySource,
        .fact "Ein sonstiger besonders schwerer Fall liegt vor" d.otherSevere [severeSource]]]

def Debtor.bk (d : Debtor) (n : Nat) (src : String) : Guard := .all [
  .fact "Vorsatz hinsichtlich der Handlung" d.intent [src],
  d.act n,
  d.condition bkCondSource]

def Debtor.bkNegligent (d : Debtor) : Guard := .all [
  .fact "Der Täter handelt fahrlässig" d.negligentAct [bkNegligentSource],
  d.listedAct bkNegligentCodes,
  d.condition bkCondSource]

def Debtor.findings (d : Debtor) : List (Branch String) :=
  (nrTable.map fun t =>
    ⟨s!"stgb-283-1-nr-{t.2.1}", [introSource, t.2.2], d.actor,
      s!"Bankrott (§ 283 Abs. 1 Nr. {t.2.1}): {basicRange.text}", d.abs1 t.1 t.2.2, none⟩) ++
  [⟨"stgb-283-2-causing", [causeSource], d.actor,
      s!"Bankrott durch Herbeiführen der Krise: {basicRange.text}", d.abs2, none⟩,
   ⟨"stgb-283-3-attempt", [attemptSource], d.actor,
      s!"Versuchter Bankrott: {basicRange.text} (Versuchsmilderung möglich)", d.abs3, none⟩,
   ⟨"stgb-283-4-1-unaware", [unawareSource], d.actor,
      s!"Fahrlässige Unkenntnis der Krise: {lesserRange.text}", d.abs4Unaware, none⟩,
   ⟨"stgb-283-4-2-reckless", [recklessSource], d.actor,
      s!"Leichtfertiges Herbeiführen der Krise: {lesserRange.text}", d.abs4Reckless, none⟩,
   ⟨"stgb-283-5-1-negligent-unaware", [negligentUnawareSource], d.actor,
      s!"Fahrlässige Handlung bei fahrlässiger Unkenntnis: {lesserRange.text}", d.abs5Unaware, none⟩,
   ⟨"stgb-283-5-2-negligent-causing", [negligentCauseSource], d.actor,
      s!"Fahrlässige Handlung bei leichtfertigem Herbeiführen: {lesserRange.text}", d.abs5Reckless, none⟩,
   ⟨"stgb-283-6-condition", [condSource], d.actor,
      "Die objektive Strafbarkeitsbedingung ist erfüllt", d.condition condSource, none⟩,
   ⟨"stgb-283a-severe", [severeSource, regularSource], d.actor,
      s!"Besonders schwerer Fall des Bankrotts: {severeRange.text}", d.severe, none⟩,
   ⟨"stgb-283a-gain", [regularSource, gainSource], d.actor,
      s!"Regelbeispiel Gewinnsucht: {severeRange.text}", d.example 1 gainSource, none⟩,
   ⟨"stgb-283a-many", [regularSource, manySource], d.actor,
      s!"Regelbeispiel Gefährdung vieler Personen: {severeRange.text}", d.example 2 manySource, none⟩] ++
  (bkTable.map fun t =>
    ⟨s!"stgb-283b-1-nr-{t.2.1}", [bkIntroSource, t.2.2], d.actor,
      s!"Verletzung der Buchführungspflicht (§ 283b Abs. 1 Nr. {t.2.1}): {lesserRange.text}", d.bk t.1 t.2.2, none⟩) ++
  [⟨"stgb-283b-2-negligent", [bkNegligentSource], d.actor,
      s!"Fahrlässige Verletzung der Buchführungspflicht: {negligentBookRange.text}", d.bkNegligent, none⟩,
   ⟨"stgb-283b-3-condition", [bkCondSource], d.actor,
      "Die Strafbarkeitsbedingung des § 283 Abs. 6 ist erfüllt", d.condition bkCondSource, none⟩]

/-- Gläubigerbegünstigung nach § 283c. -/
structure Favour where
  actor : String
  knowsInsolvency : Evidence := .yes
  granted : Evidence := .yes
  /-- Der Gläubiger hat einen Anspruch auf Sicherheit oder Befriedigung; Art und Zeit sind kongruent. -/
  claimExists : Evidence := .yes
  kindCongruent : Evidence := .yes
  timeCongruent : Evidence := .yes
  preferred : Evidence := .yes
  /-- Absicht oder Wissentlichkeit hinsichtlich der Begünstigung. -/
  intentToFavour : Evidence := .yes
  attemptStarted : Evidence := .no
  completed : Bool := true
  stopped : Evidence := .no
  opened : Evidence := .no
  dismissed : Evidence := .no
  deriving Repr

def Favour.incongruent (f : Favour) (src : String) : Guard := .any [
  .deny (.fact "Der Gläubiger hat einen Anspruch auf Sicherheit oder Befriedigung" f.claimExists [src]),
  .deny (.fact "Der Gläubiger hat den Anspruch gerade in dieser Art" f.kindCongruent [src]),
  .deny (.fact "Der Gläubiger hat den Anspruch gerade zu dieser Zeit" f.timeCongruent [src])]

def Favour.condition (f : Favour) : Guard := .any [
  .fact "Der Täter hat seine Zahlungen eingestellt" f.stopped [favourCondSource],
  .fact "Über das Vermögen ist das Insolvenzverfahren eröffnet" f.opened [favourCondSource],
  .fact "Der Eröffnungsantrag ist mangels Masse abgewiesen" f.dismissed [favourCondSource]]

def Favour.offence (f : Favour) : Guard := .all [
  .fact "Der Täter kennt seine Zahlungsunfähigkeit" f.knowsInsolvency [favourSource],
  .fact "Dem Gläubiger wird eine Sicherheit oder Befriedigung gewährt" f.granted [favourSource],
  f.incongruent favourSource,
  .fact "Der Gläubiger wird vor den übrigen Gläubigern begünstigt" f.preferred [favourSource],
  .fact "Absicht oder Wissentlichkeit der Begünstigung" f.intentToFavour [favourSource],
  f.condition]

def Favour.attempt (f : Favour) : Guard := .all [
  .fact "Der Täter kennt seine Zahlungsunfähigkeit" f.knowsInsolvency [favourAttemptSource],
  .fact "Unmittelbares Ansetzen" f.attemptStarted [favourAttemptSource],
  f.incongruent favourAttemptSource,
  .fact "Absicht oder Wissentlichkeit der Begünstigung" f.intentToFavour [favourAttemptSource],
  .check "Die Tat ist nicht vollendet" (!f.completed),
  f.condition]

def Favour.findings (f : Favour) : List (Branch String) :=
  [⟨"stgb-283c-1-favouring", [favourSource], f.actor,
      s!"Gläubigerbegünstigung: {lesserRange.text}", f.offence, none⟩,
   ⟨"stgb-283c-2-attempt", [favourAttemptSource], f.actor,
      s!"Versuchte Gläubigerbegünstigung: {lesserRange.text} (Versuchsmilderung möglich)", f.attempt, none⟩,
   ⟨"stgb-283c-3-condition", [favourCondSource], f.actor,
      "Die Strafbarkeitsbedingung des § 283 Abs. 6 ist erfüllt", f.condition, none⟩]

/-- Schuldnerbegünstigung nach § 283d. -/
structure Third where
  actor : String
  intent : Evidence := .yes
  /-- Nr. 1: Kenntnis der dem anderen drohenden Zahlungsunfähigkeit. -/
  knowsThreat : Evidence := .no
  /-- Nr. 2: Tat nach Zahlungseinstellung oder im Insolvenz- oder Eröffnungsverfahren des anderen. -/
  inProceedings : Evidence := .no
  /-- Vermögensbestandteile des anderen, die zur Insolvenzmasse gehören. -/
  massAssets : Evidence := .yes
  /-- Beiseiteschaffen, Verheimlichen oder wirtschaftswidriges Zerstören. -/
  diverted : Evidence := .yes
  consentOrBenefit : Evidence := .yes
  attemptStarted : Evidence := .no
  completed : Bool := true
  otherStopped : Evidence := .no
  otherOpened : Evidence := .no
  otherDismissed : Evidence := .no
  regularExamples : List Nat := []
  regularEffectRebutted : Evidence := .no
  otherSevere : Evidence := .no
  deriving Repr

def Third.condition (t : Third) : Guard := .any [
  .fact "Der andere hat seine Zahlungen eingestellt" t.otherStopped [thirdCondSource],
  .fact "Über das Vermögen des anderen ist das Insolvenzverfahren eröffnet" t.otherOpened [thirdCondSource],
  .fact "Der Eröffnungsantrag über das Vermögen des anderen ist mangels Masse abgewiesen" t.otherDismissed [thirdCondSource]]

def Third.body (t : Third) : Guard := .all [
  .fact "Vorsatz" t.intent [thirdSource],
  .fact "Vermögensbestandteile des anderen, die zur Insolvenzmasse gehören" t.massAssets [thirdSource],
  .fact "Beiseiteschaffen, Verheimlichen oder wirtschaftswidriges Zerstören" t.diverted [thirdSource],
  .fact "Mit Einwilligung des anderen oder zu dessen Gunsten" t.consentOrBenefit [thirdSource],
  t.condition]

def Third.nr1 (t : Third) : Guard := .all [t.body, .fact "Kenntnis der dem anderen drohenden Zahlungsunfähigkeit" t.knowsThreat [third1Source]]

def Third.nr2 (t : Third) : Guard := .all [t.body,
  .fact "Nach Zahlungseinstellung oder im Insolvenz- oder Eröffnungsverfahren des anderen" t.inProceedings [third2Source]]

def Third.attempt (t : Third) : Guard := .all [
  .fact "Vorsatz" t.intent [thirdAttemptSource],
  .any [.fact "Kenntnis der dem anderen drohenden Zahlungsunfähigkeit" t.knowsThreat [thirdAttemptSource],
        .fact "Nach Zahlungseinstellung oder im Verfahren des anderen" t.inProceedings [thirdAttemptSource]],
  .fact "Vermögensbestandteile des anderen, die zur Insolvenzmasse gehören" t.massAssets [thirdAttemptSource],
  .fact "Mit Einwilligung des anderen oder zu dessen Gunsten" t.consentOrBenefit [thirdAttemptSource],
  .fact "Unmittelbares Ansetzen" t.attemptStarted [thirdAttemptSource],
  .check "Die Tat ist nicht vollendet" (!t.completed),
  t.condition]

def Third.basic (t : Third) : Guard := .any [t.nr1, t.nr2, t.attempt]

def Third.example (t : Third) (n : Nat) (src : String) : Guard := .all [
  t.basic,
  .check s!"Das Regelbeispiel Nr. {n} ist verwirklicht" (t.regularExamples.contains n),
  .deny (.fact "Die Regelwirkung ist durch besondere Umstände widerlegt" t.regularEffectRebutted [src])]

def Third.severe (t : Third) : Guard := .all [
  t.basic,
  .any [t.example 1 thirdGainSource, t.example 2 thirdManySource,
        .fact "Ein sonstiger besonders schwerer Fall liegt vor" t.otherSevere [thirdSevereSource]]]

def Third.findings (t : Third) : List (Branch String) :=
  [⟨"stgb-283d-1-nr-1", [thirdSource, third1Source], t.actor,
      s!"Schuldnerbegünstigung (Nr. 1): {basicRange.text}", t.nr1, none⟩,
   ⟨"stgb-283d-1-nr-2", [thirdSource, third2Source], t.actor,
      s!"Schuldnerbegünstigung (Nr. 2): {basicRange.text}", t.nr2, none⟩,
   ⟨"stgb-283d-2-attempt", [thirdAttemptSource], t.actor,
      s!"Versuchte Schuldnerbegünstigung: {basicRange.text} (Versuchsmilderung möglich)", t.attempt, none⟩,
   ⟨"stgb-283d-3-severe", [thirdSevereSource, thirdRegularSource], t.actor,
      s!"Besonders schwerer Fall der Schuldnerbegünstigung: {severeRange.text}", t.severe, none⟩,
   ⟨"stgb-283d-3-gain", [thirdRegularSource, thirdGainSource], t.actor,
      s!"Regelbeispiel Gewinnsucht: {severeRange.text}", t.example 1 thirdGainSource, none⟩,
   ⟨"stgb-283d-3-many", [thirdRegularSource, thirdManySource], t.actor,
      s!"Regelbeispiel Gefährdung vieler Personen: {severeRange.text}", t.example 2 thirdManySource, none⟩,
   ⟨"stgb-283d-4-condition", [thirdCondSource], t.actor,
      "Die Strafbarkeitsbedingung in der Person des anderen ist erfüllt", t.condition, none⟩]

namespace Examples

def bank : Debtor := { actor := "Anna Keller", overindebted := .yes, acts := [1], opened := .yes }
def causer : Debtor := { actor := "Anna Keller", acts := [2], crisisCaused := .yes, opened := .yes }
def unawareDebtor : Debtor :=
  { actor := "Anna Keller", insolvent := .yes, acts := [3], crisisKnown := .no, unaware := .yes, dismissed := .yes }
def bookkeeper : Debtor := { actor := "Anna Keller", acts := [5], stopped := .yes }
def fav : Favour := { actor := "Bernd Roth", kindCongruent := .no, opened := .yes }
def helper : Third := { actor := "Clara Vogt", knowsThreat := .yes, otherStopped := .yes }

theorem crisis_and_condition_are_needed :
    (bank.abs1 1 nr1Source).established ∧
    (({ bank with overindebted := .no } : Debtor).abs1 1 nr1Source).established false ∧
    (({ bank with overindebted := .no, threatened := .yes } : Debtor).abs1 1 nr1Source).established ∧
    (({ bank with opened := .no } : Debtor).abs1 1 nr1Source).established false ∧
    (({ bank with opened := .no, dismissed := .yes } : Debtor).abs1 1 nr1Source).established ∧
    (({ bank with opened := .no, stopped := .yes } : Debtor).condition condSource).established ∧
    (({ bank with acts := [] } : Debtor).abs1 1 nr1Source).established false ∧
    (({ bank with crisisKnown := .no } : Debtor).abs1 1 nr1Source).established false := by decide

theorem causing_the_crisis_needs_no_prior_crisis :
    causer.abs2.established ∧ (causer.abs1 2 nr2Source).established false ∧
    ({ causer with crisisCaused := .no } : Debtor).abs2.established false ∧
    ({ causer with opened := .no } : Debtor).abs2.established false ∧
    ({ bank with attemptStarted := .yes, completed := false } : Debtor).abs3.established ∧
    ({ bank with attemptStarted := .yes } : Debtor).abs3.established false ∧
    ({ bank with attemptStarted := .yes, completed := false, opened := .no } : Debtor).abs3.established false := by decide

theorem negligence_reaches_only_listed_acts :
    unawareDebtor.abs4Unaware.established ∧ (unawareDebtor.abs1 3 nr3Source).established false ∧
    ({ unawareDebtor with negligentAct := .yes } : Debtor).abs5Unaware.established false ∧
    ({ unawareDebtor with acts := [5], intent := .no, negligentAct := .yes } : Debtor).abs5Unaware.established ∧
    ({ unawareDebtor with acts := [1], intent := .no, negligentAct := .yes } : Debtor).abs5Unaware.established false ∧
    ({ causer with causedRecklessly := .yes } : Debtor).abs4Reckless.established ∧
    ({ causer with causedRecklessly := .yes, acts := [7], negligentAct := .yes } : Debtor).abs5Reckless.established ∧
    ({ causer with causedRecklessly := .yes, acts := [1], negligentAct := .yes } : Debtor).abs5Reckless.established false ∧
    causer.abs4Reckless.established false := by decide

theorem severe_case_needs_basic_offence_and_regular_example :
    ({ bank with regularExamples := [1] } : Debtor).severe.established ∧
    (({ bank with regularExamples := [2] } : Debtor).example 2 manySource).established ∧
    (({ bank with regularExamples := [1], regularEffectRebutted := .yes } : Debtor).example 1 gainSource).established false ∧
    ({ bank with regularExamples := [] } : Debtor).severe.established false ∧
    ({ bank with otherSevere := .yes } : Debtor).severe.established ∧
    ({ unawareDebtor with regularExamples := [1] } : Debtor).severe.established false ∧
    severeRange.minMonths = 6 ∧ severeRange.maxMonths = 120 := by decide

theorem bookkeeping_offence_needs_no_crisis :
    (bookkeeper.bk 5 bk1Source).established ∧ (bookkeeper.abs1 5 nr5Source).established false ∧
    (({ bookkeeper with stopped := .no } : Debtor).bk 5 bk1Source).established false ∧
    (({ bookkeeper with acts := [71] } : Debtor).bk 71 bk3bSource).established ∧
    ({ bookkeeper with intent := .no, negligentAct := .yes } : Debtor).bkNegligent.established ∧
    ({ bookkeeper with intent := .no, negligentAct := .yes, acts := [6] } : Debtor).bkNegligent.established false ∧
    (({ bookkeeper with overindebted := .yes } : Debtor).abs1 5 nr5Source).established := by decide

theorem congruent_satisfaction_is_no_favouring :
    fav.offence.established ∧
    ({ fav with kindCongruent := .yes } : Favour).offence.established false ∧
    ({ fav with kindCongruent := .yes, timeCongruent := .no } : Favour).offence.established ∧
    ({ fav with kindCongruent := .yes, claimExists := .no } : Favour).offence.established ∧
    ({ fav with knowsInsolvency := .no } : Favour).offence.established false ∧
    ({ fav with intentToFavour := .no } : Favour).offence.established false ∧
    ({ fav with opened := .no } : Favour).offence.established false ∧
    ({ fav with granted := .no, attemptStarted := .yes, completed := false } : Favour).attempt.established := by decide

theorem third_party_needs_the_others_crisis :
    helper.nr1.established ∧ helper.nr2.established false ∧
    ({ helper with knowsThreat := .no, inProceedings := .yes } : Third).nr2.established ∧
    ({ helper with otherStopped := .no } : Third).nr1.established false ∧
    ({ helper with consentOrBenefit := .no } : Third).nr1.established false ∧
    ({ helper with attemptStarted := .yes, completed := false, diverted := .no } : Third).attempt.established ∧
    ({ helper with regularExamples := [2] } : Third).severe.established ∧
    (({ helper with regularExamples := [2], regularEffectRebutted := .yes } : Third).example 2 thirdManySource).established false := by decide

private def demo (id description : String) (d : Debtor) : PackageCase :=
  ⟨"stgb-" ++ id, description, d.findings, none, [],
    ["Handlung, Krise, Kenntnis, Fahrlässigkeit und Strafbarkeitsbedingung sind festgestellt."]⟩

private def demoFavour (id description : String) (f : Favour) : PackageCase :=
  ⟨"stgb-" ++ id, description, f.findings, none, [],
    ["Zahlungsunfähigkeit, Anspruch des Gläubigers, Absicht und Strafbarkeitsbedingung sind festgestellt."]⟩

private def demoThird (id description : String) (t : Third) : PackageCase :=
  ⟨"stgb-" ++ id, description, t.findings, none, [],
    ["Krise des anderen, Beiseiteschaffen, Einwilligung und Strafbarkeitsbedingung sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "283-nr1-conceal" "Die überschuldete Schuldnerin schafft vor der Eröffnung des Insolvenzverfahrens Warenbestände beiseite." bank,
  demo "283-no-crisis" "Die Inhaberin verschenkt Vermögen, ist aber weder überschuldet noch zahlungsunfähig; später wird dennoch das Verfahren eröffnet."
    { bank with overindebted := .no },
  demo "283-no-condition" "Die überschuldete Schuldnerin schafft Waren beiseite, stellt aber nicht ein und es kommt nicht zum Insolvenzverfahren; Abs. 6 fehlt."
    { bank with opened := .no },
  demo "283-nr5-books" "Der zahlungsunfähige Kaufmann führt keine Handelsbücher, nachdem er seine Zahlungen eingestellt hat."
    { bookkeeper with insolvent := .yes },
  demo "283-nr2-nr3-speculation-credit" "Der Inhaber spekuliert mit Wertpapieren und verkauft auf Kredit beschaffte Waren weit unter Wert, während er überschuldet ist."
    { bank with acts := [2, 3] },
  demo "283-nr6-records" "Der überschuldete Kaufmann vernichtet Geschäftsunterlagen vor Ablauf der Aufbewahrungsfrist."
    { bank with acts := [6] },
  demo "283-nr7-balance-sheet" "Der Kaufmann stellt in drohender Zahlungsunfähigkeit die Bilanz irreführend und das Inventar nicht rechtzeitig auf; das Verfahren wird eröffnet."
    { bank with overindebted := .no, threatened := .yes, acts := [7, 71] },
  demo "283-nr8-other-reduction" "Die Schuldnerin verschleiert ihre geschäftlichen Verhältnisse in grob wirtschaftswidriger Weise, während sie überschuldet ist."
    { bank with acts := [4, 8] },
  demo "283-abs2-causing" "Der Inhaber verspielt Betriebsvermögen und führt dadurch erst die Zahlungsunfähigkeit herbei; später wird die Eröffnung mangels Masse abgewiesen."
    { causer with opened := .no, dismissed := .yes },
  demo "283-abs3-attempt" "Die überschuldete Schuldnerin lässt Maschinen zum Abtransport bereitstellen, die Tat wird vor der Ausführung entdeckt."
    { bank with attemptStarted := .yes, completed := false, stopped := .yes, opened := .no },
  demo "283-abs4-unaware" "Der Kaufmann vernichtet Unterlagen vorsätzlich und erkennt aus Nachlässigkeit nicht, dass er zahlungsunfähig ist."
    unawareDebtor,
  demo "283-abs4-reckless" "Die Geschäftsführerin spekuliert und führt die Überschuldung leichtfertig herbei."
    { causer with acts := [2], causedRecklessly := .yes },
  demo "283-abs5-negligent-books" "Aus Unachtsamkeit führt der Kaufmann die Bücher falsch und bemerkt die Überschuldung fahrlässig nicht."
    { unawareDebtor with acts := [5], intent := .no, negligentAct := .yes },
  demo "283-abs5-negligent-causing" "Aus Unachtsamkeit führt der Kaufmann die Bücher so, dass er leichtfertig die eigene Zahlungsunfähigkeit herbeiführt."
    { causer with acts := [5], intent := .no, negligentAct := .yes, causedRecklessly := .yes },
  demo "283-abs5-not-listed" "Der Kaufmann schafft aus Unachtsamkeit Vermögen beiseite (Nr. 1); fahrlässiges Beiseiteschaffen ist nicht strafbar."
    { unawareDebtor with acts := [1], intent := .no, negligentAct := .yes },
  demo "283a-gain" "Die überschuldete Schuldnerin schafft aus Gewinnsucht Vermögen beiseite."
    { bank with regularExamples := [1] },
  demo "283a-many-people" "Der Verwalter fremder Anlegergelder verbraucht sie in der Krise wissentlich und bringt viele Anleger in wirtschaftliche Not."
    { bank with regularExamples := [2] },
  demo "283a-rebutted" "Die Gewinnsucht liegt vor, die Regelwirkung ist durch besondere Umstände widerlegt."
    { bank with regularExamples := [1], regularEffectRebutted := .yes },
  demo "283a-negligent-no-severe" "Bei fahrlässiger Unkenntnis nach Abs. 4 gibt es keinen besonders schweren Fall nach § 283a."
    { unawareDebtor with regularExamples := [1] },
  demo "283b-outside-crisis" "Der Kaufmann führt keine Bücher und hat Zahlungen eingestellt, war aber im Tatzeitpunkt weder überschuldet noch zahlungsunfähig."
    bookkeeper,
  demo "283b-no-condition" "Der Kaufmann führt keine Bücher, doch es fehlt jede Strafbarkeitsbedingung."
    { bookkeeper with stopped := .no },
  demo "283b-records-and-balance" "Der Kaufmann vernichtet Unterlagen vor Ablauf der Aufbewahrungsfrist und stellt die Bilanz falsch auf; das Verfahren wird eröffnet."
    { bookkeeper with acts := [6, 7, 71], opened := .yes },
  demo "283b-negligent" "Der Kaufmann lässt die Buchführung aus Unachtsamkeit liegen; nach Zahlungseinstellung entfällt Abs. 1, es bleibt die Fahrlässigkeitsvariante."
    { bookkeeper with intent := .no, negligentAct := .yes },
  demoFavour "283c-incongruent-security" "Der zahlungsunfähige Schuldner bestellt einem Lieferanten, der nur eine ungesicherte Forderung hat, ein Pfandrecht, um ihn vor den anderen zu bevorzugen." fav,
  demoFavour "283c-congruent" "Der zahlungsunfähige Schuldner zahlt die fällige Rechnung des Lieferanten in der geschuldeten Art; die Befriedigung ist kongruent."
    { fav with kindCongruent := .yes },
  demoFavour "283c-premature" "Der Schuldner zahlt vorzeitig eine noch nicht fällige Forderung eines Gläubigers."
    { fav with kindCongruent := .yes, timeCongruent := .no },
  demoFavour "283c-attempt" "Der Schuldner will einem Gläubiger eine inkongruente Sicherheit einräumen, wird aber vor der Einräumung gestört."
    { fav with granted := .no, attemptStarted := .yes, completed := false },
  demoFavour "283c-no-knowledge" "Der Schuldner hält sich für solvent und zahlt vorzeitig."
    { fav with knowsInsolvency := .no },
  demoThird "283d-nr1-threatened" "Ein Freund schafft in Kenntnis der drohenden Zahlungsunfähigkeit des Schuldners dessen Maschinen mit dessen Einwilligung beiseite." helper,
  demoThird "283d-nr2-in-proceedings" "Ein Verwandter versteckt nach Eröffnung des Verfahrens Wertgegenstände des Schuldners zu dessen Gunsten."
    { helper with knowsThreat := .no, inProceedings := .yes, otherStopped := .no, otherOpened := .yes },
  demoThird "283d-no-consent" "Ein Dritter nimmt ohne Einwilligung und nicht zugunsten des Schuldners dessen Sachen weg."
    { helper with consentOrBenefit := .no },
  demoThird "283d-attempt" "Ein Dritter will Vermögen des Schuldners beiseiteschaffen, wird aber vorher gestellt."
    { helper with attemptStarted := .yes, completed := false, diverted := .no },
  demoThird "283d-severe-gain" "Der Dritte handelt aus Gewinnsucht, indem er sich einen Anteil des beiseitegeschafften Vermögens versprechen lässt."
    { helper with regularExamples := [1] },
  demoThird "283d-many-people" "Der Dritte bringt wissentlich viele Gläubiger in wirtschaftliche Not."
    { helper with regularExamples := [2] },
  demoThird "283d-no-condition" "Der andere hat weder eingestellt noch ist ein Verfahren eröffnet; die Strafbarkeitsbedingung fehlt."
    { helper with otherStopped := .no }
]

end Examples

def package : Package := ⟨"insolvency","Insolvenzstraftaten nach §§ 283, 283a, 283b, 283c, 283d StGB",Examples.cases⟩

end GermanLegalLean.StGB.Insolvency
