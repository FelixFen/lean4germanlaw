import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.Obstruction

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev benefitSource := "stgb.257.1.1.assist-to-secure-benefits"
abbrev benefitCapSource := "stgb.257.2.1.cap-by-prior-offence"
abbrev participantSource := "stgb.257.3.1.participant-not-punished"
abbrev instigatorSource := "stgb.257.3.2.instigator-of-uninvolved"
abbrev frustrateSource := "stgb.258.1.1.frustrate-punishment"
abbrev enforcementSource := "stgb.258.2.1.frustrate-enforcement"
abbrev capSource := "stgb.258.3.1.cap-by-prior-offence"
abbrev attemptSource := "stgb.258.4.1.attempt-punishable"
abbrev selfSource := "stgb.258.5.1.self-shielding"
abbrev relativeSource := "stgb.258.6.1.relative-exempt"
abbrev officialSource := "stgb.258a.1.1.official-obstruction"
abbrev officialAttemptSource := "stgb.258a.2.1.attempt-punishable"
abbrev officialNoPrivilegeSource := "stgb.258a.3.1.no-cap-no-relative-privilege"

def abs257Range : Range := { maxMonths := 60, fineMaxRates := some 360 }
def abs258Range : Range := { maxMonths := 60, fineMaxRates := some 360 }
def abs258aRange : Range := { minMonths := 6, maxMonths := 60 }
def abs258aLessSevereRange : Range := { maxMonths := 36, fineMaxRates := some 360 }

/-- § 257 Abs. 2 und § 258 Abs. 3: Die Strafe darf nicht schwerer sein als die Strafe der Vortat (hier: die Höchstdauer). -/
def cap (r prior : Range) : Range := { r with maxMonths := min r.maxMonths prior.maxMonths }

/-- Die Vortat und ihre Merkmale sind Eingaben; Vorsatz, Absicht und Angehörigeneigenschaft werden nicht hergeleitet. -/
structure Deed where
  actor : String
  /-- Ein anderer hat eine rechtswidrige Tat begangen (Vortat). -/
  priorUnlawful : Evidence := .yes
  /-- Der Täter leistet dem Vortäter Hilfe (§ 257). -/
  helped : Evidence := .no
  /-- Die Hilfe geschieht in der Absicht, dem Vortäter die Vorteile der Tat zu sichern. -/
  securingIntent : Evidence := .no
  /-- Der Täter ist wegen Beteiligung an der Vortat strafbar. -/
  participant : Evidence := .no
  /-- Der Täter stiftet einen an der Vortat Unbeteiligten zur Begünstigung an. -/
  instigatedUninvolved : Evidence := .no
  /-- Absicht oder Wissentlichkeit (§ 258). -/
  deliberate : Evidence := .no
  /-- Die Bestrafung oder Maßnahme gegen den anderen wird ganz oder zum Teil vereitelt (§ 258 Abs. 1). -/
  thwartsPunishment : Evidence := .no
  /-- Die Vollstreckung gegen den anderen wird ganz oder zum Teil vereitelt (§ 258 Abs. 2). -/
  thwartsEnforcement : Evidence := .no
  /-- Die Tat ist versucht, aber nicht vollendet. -/
  attempted : Evidence := .no
  /-- Der Täter will zugleich die eigene Bestrafung oder Vollstreckung vereiteln (§ 258 Abs. 5). -/
  selfShield : Evidence := .no
  /-- Die Tat geschieht zugunsten eines Angehörigen (§ 258 Abs. 6). -/
  forRelative : Evidence := .no
  /-- Der Täter ist Amtsträger, zur Mitwirkung am Straf- oder Maßnahmeverfahren berufen. -/
  officialProceedings : Evidence := .no
  /-- Der Täter ist Amtsträger, zur Mitwirkung an der Vollstreckung berufen. -/
  officialEnforcement : Evidence := .no
  /-- § 258a Abs. 1: minder schwerer Fall. -/
  lessSevere : Evidence := .no
  /-- Strafrahmen der Vortat; nur die Höchstdauer deckelt. -/
  prior : Range := { maxMonths := 60, fineMaxRates := some 360 }
  deriving Repr

def Deed.core257 (d : Deed) : Guard := .all [
  .fact "Ein anderer hat eine rechtswidrige Tat begangen" d.priorUnlawful [benefitSource],
  .fact "Der Täter leistet Hilfe" d.helped [benefitSource],
  .fact "Absicht, dem Vortäter die Vorteile der Tat zu sichern" d.securingIntent [benefitSource]]

def Deed.participantExcluded (d : Deed) : Guard := .all [
  .fact "Der Täter ist wegen Beteiligung an der Vortat strafbar" d.participant [participantSource],
  .deny (.fact "Anstiftung eines an der Vortat Unbeteiligten" d.instigatedUninvolved [instigatorSource])]

def Deed.benefit (d : Deed) : Guard := .all [d.core257, .deny d.participantExcluded]

def Deed.instigator (d : Deed) : Guard := .all [
  d.core257,
  .fact "Der Täter ist wegen Beteiligung an der Vortat strafbar" d.participant [instigatorSource],
  .fact "Anstiftung eines an der Vortat Unbeteiligten" d.instigatedUninvolved [instigatorSource]]

def Deed.range257 (d : Deed) : Range := cap abs257Range d.prior
def Deed.range258 (d : Deed) : Range := cap abs258Range d.prior

def Deed.core258 (d : Deed) : Guard := .all [
  .fact "Ein anderer hat eine rechtswidrige Tat begangen" d.priorUnlawful [frustrateSource],
  .fact "Absicht oder Wissentlichkeit" d.deliberate [frustrateSource],
  .any [.fact "Bestrafung wird vereitelt" d.thwartsPunishment [frustrateSource],
        .fact "Vollstreckung wird vereitelt" d.thwartsEnforcement [enforcementSource],
        .fact "Versuch" d.attempted [attemptSource]]]

def Deed.exempt258 (d : Deed) : Guard := .any [
  .fact "Selbstbegünstigung" d.selfShield [selfSource],
  .fact "Tat zugunsten eines Angehörigen" d.forRelative [relativeSource]]

def Deed.abs258_1 (d : Deed) : Guard := .all [
  .fact "Ein anderer hat eine rechtswidrige Tat begangen" d.priorUnlawful [frustrateSource],
  .fact "Absicht oder Wissentlichkeit" d.deliberate [frustrateSource],
  .fact "Bestrafung wird vereitelt" d.thwartsPunishment [frustrateSource],
  .deny d.exempt258]

def Deed.abs258_2 (d : Deed) : Guard := .all [
  .fact "Ein anderer hat eine rechtswidrige Tat begangen" d.priorUnlawful [enforcementSource],
  .fact "Absicht oder Wissentlichkeit" d.deliberate [enforcementSource],
  .fact "Vollstreckung wird vereitelt" d.thwartsEnforcement [enforcementSource],
  .deny d.exempt258]

def Deed.attempt258 (d : Deed) : Guard := .all [
  .fact "Ein anderer hat eine rechtswidrige Tat begangen" d.priorUnlawful [attemptSource],
  .fact "Absicht oder Wissentlichkeit" d.deliberate [attemptSource],
  .fact "Versuch" d.attempted [attemptSource],
  .deny d.exempt258]

def Deed.selfExempt (d : Deed) : Guard := .all [d.core258, .fact "Selbstbegünstigung" d.selfShield [selfSource]]
def Deed.relativeExempt (d : Deed) : Guard := .all [d.core258, .fact "Tat zugunsten eines Angehörigen" d.forRelative [relativeSource]]

def Deed.official (d : Deed) : Guard := .any [
  .all [.fact "Bestrafung wird vereitelt" d.thwartsPunishment [officialSource],
        .fact "Amtsträger im Straf- oder Maßnahmeverfahren" d.officialProceedings [officialSource]],
  .all [.fact "Vollstreckung wird vereitelt" d.thwartsEnforcement [officialSource],
        .fact "Amtsträger bei der Vollstreckung" d.officialEnforcement [officialSource]]]

/-- Abs. 5 gilt auch hier; Abs. 3 und 6 des § 258 nicht (§ 258a Abs. 3). -/
def Deed.abs258a (d : Deed) : Guard := .all [
  .fact "Ein anderer hat eine rechtswidrige Tat begangen" d.priorUnlawful [officialSource],
  .fact "Absicht oder Wissentlichkeit" d.deliberate [officialSource],
  d.official,
  .deny (.fact "Selbstbegünstigung" d.selfShield [selfSource])]

def Deed.attempt258a (d : Deed) : Guard := .all [
  .fact "Ein anderer hat eine rechtswidrige Tat begangen" d.priorUnlawful [officialAttemptSource],
  .fact "Absicht oder Wissentlichkeit" d.deliberate [officialAttemptSource],
  .fact "Versuch" d.attempted [officialAttemptSource],
  .any [.fact "Amtsträger im Straf- oder Maßnahmeverfahren" d.officialProceedings [officialAttemptSource],
        .fact "Amtsträger bei der Vollstreckung" d.officialEnforcement [officialAttemptSource]],
  .deny (.fact "Selbstbegünstigung" d.selfShield [selfSource])]

def Deed.findings (d : Deed) : List (Branch String) :=
  [⟨"stgb-257-1", [benefitSource], d.actor,
     s!"Begünstigung: {d.range257.text}", d.benefit, none⟩,
   ⟨"stgb-257-2-cap", [benefitCapSource, benefitSource], d.actor,
     s!"Begünstigung, Strafrahmen durch die Vortat gedeckelt: {d.range257.text}", d.benefit, none⟩,
   ⟨"stgb-257-3-participant", [participantSource], d.actor,
     "Straflos: wegen Beteiligung an der Vortat strafbar", .all [d.core257, d.participantExcluded], none⟩,
   ⟨"stgb-257-3-instigator", [instigatorSource, participantSource], d.actor,
     "Strafbar trotz Beteiligung: Anstiftung eines Unbeteiligten zur Begünstigung", d.instigator, none⟩,
   ⟨"stgb-258-1", [frustrateSource], d.actor,
     s!"Strafvereitelung: {d.range258.text}", d.abs258_1, none⟩,
   ⟨"stgb-258-2", [enforcementSource], d.actor,
     s!"Vollstreckungsvereitelung: {d.range258.text}", d.abs258_2, none⟩,
   ⟨"stgb-258-3-cap", [capSource, frustrateSource, enforcementSource], d.actor,
     s!"Strafvereitelung, Strafrahmen durch die Vortat gedeckelt: {d.range258.text}", .any [d.abs258_1, d.abs258_2], none⟩,
   ⟨"stgb-258-4-attempt", [attemptSource], d.actor,
     "Versuchte Strafvereitelung ist strafbar", d.attempt258, none⟩,
   ⟨"stgb-258-5-self", [selfSource], d.actor,
     "Straflos: Selbstbegünstigung", d.selfExempt, none⟩,
   ⟨"stgb-258-6-relative", [relativeSource], d.actor,
     "Straffrei: Tat zugunsten eines Angehörigen", d.relativeExempt, none⟩,
   ⟨"stgb-258a-1", [officialSource, frustrateSource, enforcementSource], d.actor,
     s!"Strafvereitelung im Amt: {abs258aRange.text}", d.abs258a, none⟩,
   ⟨"stgb-258a-1-less-severe", [officialSource], d.actor,
     s!"Strafvereitelung im Amt, minder schwerer Fall: {abs258aLessSevereRange.text}",
     .all [d.abs258a, .fact "Minder schwerer Fall" d.lessSevere [officialSource]], none⟩,
   ⟨"stgb-258a-2-attempt", [officialAttemptSource], d.actor,
     "Versuchte Strafvereitelung im Amt ist strafbar", d.attempt258a, none⟩,
   ⟨"stgb-258a-3-no-privilege", [officialNoPrivilegeSource, relativeSource, capSource], d.actor,
     "Strafbar im Amt trotz Angehörigen und ohne Deckelung durch die Vortat",
     .all [d.abs258a, .fact "Tat zugunsten eines Angehörigen" d.forRelative [officialNoPrivilegeSource]], none⟩]

namespace Examples

def secure : Deed := { actor := "Berta", helped := .yes, securingIntent := .yes }
def flight : Deed := { actor := "Berta", helped := .yes, deliberate := .yes, thwartsPunishment := .yes }
def frustrate : Deed := { actor := "Berta", deliberate := .yes, thwartsPunishment := .yes }
def enforcement : Deed := { actor := "Berta", deliberate := .yes, thwartsEnforcement := .yes }
def attempt : Deed := { actor := "Berta", deliberate := .yes, attempted := .yes }
def officer : Deed := { actor := "Kommissar Kurt", deliberate := .yes, thwartsPunishment := .yes, officialProceedings := .yes }

theorem benefit_needs_securing_intent_and_unlawful_prior_act_not_mere_flight_help :
    secure.benefit.established ∧
    ({ secure with securingIntent := .no } : Deed).benefit.established false ∧
    ({ secure with priorUnlawful := .no } : Deed).benefit.established false ∧
    ({ secure with helped := .no } : Deed).benefit.established false ∧
    flight.benefit.established false ∧ flight.abs258_1.established := by decide

theorem participants_in_the_prior_offence_are_not_punished_unless_they_instigate_an_uninvolved :
    ({ secure with participant := .yes } : Deed).benefit.established false ∧
    ({ secure with participant := .yes } : Deed).participantExcluded.established ∧
    ({ secure with participant := .yes, instigatedUninvolved := .yes } : Deed).benefit.established ∧
    ({ secure with participant := .yes, instigatedUninvolved := .yes } : Deed).instigator.established ∧
    ({ secure with participant := .yes } : Deed).instigator.established false := by decide

theorem penalty_is_capped_by_the_prior_offence_but_not_for_officials :
    secure.range257.maxMonths = 60 ∧
    ({ secure with prior := { maxMonths := 6 } } : Deed).range257.maxMonths = 6 ∧
    ({ secure with prior := { maxMonths := 120 } } : Deed).range257.maxMonths = 60 ∧
    ({ frustrate with prior := { maxMonths := 12 } } : Deed).range258.maxMonths = 12 ∧
    abs258aRange.maxMonths = 60 ∧ abs258aRange.minMonths = 6 ∧
    abs258aRange.minMonths > abs258Range.minMonths := by decide

theorem obstruction_needs_deliberateness_and_yields_to_self_shielding_and_relatives :
    frustrate.abs258_1.established ∧ enforcement.abs258_2.established ∧
    enforcement.abs258_1.established false ∧
    ({ frustrate with deliberate := .no } : Deed).abs258_1.established false ∧
    ({ frustrate with priorUnlawful := .no } : Deed).abs258_1.established false ∧
    ({ frustrate with selfShield := .yes } : Deed).abs258_1.established false ∧
    ({ frustrate with selfShield := .yes } : Deed).selfExempt.established ∧
    ({ frustrate with forRelative := .yes } : Deed).abs258_1.established false ∧
    ({ frustrate with forRelative := .yes } : Deed).relativeExempt.established := by decide

theorem attempts_are_punishable_under_258_and_258a :
    attempt.attempt258.established ∧
    ({ attempt with deliberate := .no } : Deed).attempt258.established false ∧
    ({ attempt with selfShield := .yes } : Deed).attempt258.established false ∧
    ({ attempt with officialProceedings := .yes } : Deed).attempt258a.established ∧
    attempt.attempt258a.established false := by decide

theorem officials_are_punished_under_258a_without_relative_privilege :
    officer.abs258a.established ∧
    frustrate.abs258a.established false ∧
    ({ officer with thwartsPunishment := .no, thwartsEnforcement := .yes } : Deed).abs258a.established false ∧
    ({ officer with forRelative := .yes } : Deed).abs258a.established ∧
    ({ officer with forRelative := .yes } : Deed).abs258_1.established false ∧
    ({ officer with selfShield := .yes } : Deed).abs258a.established false ∧
    ({ officer with lessSevere := .yes } : Deed).abs258a.established ∧
    abs258aLessSevereRange.maxMonths = 36 := by decide

private def demo (id description : String) (d : Deed) : PackageCase :=
  ⟨"stgb-" ++ id, description, d.findings, none, [],
    ["Vortat, Absicht, Vorsatz, Angehörigeneigenschaft, Amtsträgerstellung und Strafrahmen der Vortat sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "257-1-secure" "Berta versteckt die Beute ihres Bekannten Paul, damit er die Vorteile seines Diebstahls behält." secure,
  demo "257-1-flight-help" "Berta fährt den Dieb Paul zum Bahnhof, damit er der Polizei entkommt; Vorteile sichern will sie nicht." flight,
  demo "257-1-no-prior-offence" "Berta hilft, aber Paul hat keine rechtswidrige Tat begangen." { secure with priorUnlawful := .no },
  demo "257-2-capped" "Die Vortat ist ein geringfügiger Diebstahl mit Höchststrafe von sechs Monaten; die Begünstigung ist darauf gedeckelt." { secure with prior := { maxMonths := 6 } },
  demo "257-3-participant" "Berta hat beim Diebstahl selbst als Mittäterin mitgewirkt und verwahrt später die Beute." { secure with participant := .yes },
  demo "257-3-instigator" "Berta, Mittäterin der Vortat, stiftet den unbeteiligten Max an, die Beute zu verstecken." { secure with participant := .yes, instigatedUninvolved := .yes },
  demo "258-1-frustrate" "Berta gibt gegenüber der Polizei wissentlich ein falsches Alibi für Paul und vereitelt dessen Bestrafung." frustrate,
  demo "258-1-not-deliberate" "Berta vereitelt unabsichtlich und ohne es zu wissen die Bestrafung, weil sie sich irrt." { frustrate with deliberate := .no },
  demo "258-2-enforcement" "Berta versteckt den verurteilten Paul vor dem Strafvollzug." enforcement,
  demo "258-3-capped" "Die Vortat ist mit höchstens einem Jahr bedroht; die Strafvereitelung ist darauf gedeckelt." { frustrate with prior := { maxMonths := 12 } },
  demo "258-4-attempt" "Berta will Paul decken, die Polizei durchschaut das falsche Alibi sofort; der Erfolg bleibt aus." attempt,
  demo "258-5-self" "Berta und Paul haben die Tat gemeinsam begangen; Berta deckt ihn und zugleich sich selbst." { frustrate with selfShield := .yes },
  demo "258-6-relative" "Bertas Bruder Paul hat getötet; Berta gibt ihm ein falsches Alibi." { frustrate with forRelative := .yes },
  demo "258a-1-official" "Kommissar Kurt unterschlägt Beweismittel und vereitelt in dem von ihm mitgeführten Verfahren die Bestrafung." officer,
  demo "258a-1-not-official" "Berta, eine Privatperson, unterschlägt Beweismittel; § 258a gilt für sie nicht." frustrate,
  demo "258a-1-less-severe" "Kommissar Kurt vereitelt die Bestrafung in einem minder schweren Fall." { officer with lessSevere := .yes },
  demo "258a-2-attempt" "Staatsanwältin Sara will ein Verfahren hintertreiben; die Absicht scheitert." { attempt with officialProceedings := .yes },
  demo "258a-3-relative" "Kommissar Kurt unterschlägt Beweise zugunsten seines Bruders; das Angehörigenprivileg gilt für ihn nicht." { officer with forRelative := .yes }
]

end Examples

def package : Package := ⟨"obstruction", "Begünstigung und Strafvereitelung nach §§ 257, 258, 258a StGB", Examples.cases⟩

end GermanLegalLean.StGB.Obstruction
