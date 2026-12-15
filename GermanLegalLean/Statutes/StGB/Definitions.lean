import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.StGB.Definitions

open BGB (Branch Package PackageCase)

abbrev youthSource := "stgb.10.1.youth-and-young-adults"
abbrev relativeSource := "stgb.11.1.1.1.relative"
abbrev officialSource := "stgb.11.1.1.2.public-official"
abbrev euOfficialSource := "stgb.11.1.1.2a.european-public-official"
abbrev judgeSource := "stgb.11.1.1.3.judge"
abbrev obligatedSource := "stgb.11.1.1.4.specially-obligated"
abbrev unlawfulActSource := "stgb.11.1.1.5.unlawful-act"
abbrev undertakingSource := "stgb.11.1.1.6.undertaking"
abbrev authoritySource := "stgb.11.1.1.7.authority"
abbrev measureSource := "stgb.11.1.1.8.measure"
abbrev considerationSource := "stgb.11.1.1.9.consideration"
abbrev intentSource := "stgb.11.2.1.intent-negligence-combination"
abbrev contentSource := "stgb.11.3.1.content"

/-- Sachverhalt für die Begriffsbestimmungen der §§ 10, 11 StGB; jedes Feld ist eine festgestellte Tatsache. -/
structure Subject where
  actor : String
  /-- § 10: Die Tat ist von einem Jugendlichen oder Heranwachsenden begangen. -/
  youthOrYoungAdult : Evidence := .no
  /-- § 10: Das Jugendgerichtsgesetz bestimmt für den Punkt etwas anderes. -/
  jggDeviates : Evidence := .no
  /-- Nr. 1: Verwandter gerader Linie. -/
  directLineKin : Evidence := .no
  /-- Nr. 1: Verschwägerter gerader Linie, auch bei erloschener Schwägerschaft. -/
  directLineInLaw : Evidence := .no
  /-- Nr. 1: Ehegatte (bestehende Ehe). -/
  spouse : Evidence := .no
  /-- Nr. 1: Lebenspartner (bestehende Lebenspartnerschaft). -/
  civilPartner : Evidence := .no
  /-- Nr. 1: Verlobter. -/
  fiance : Evidence := .no
  /-- Nr. 1: Geschwister. -/
  sibling : Evidence := .no
  /-- Nr. 1: Ehegatte oder Lebenspartner der Geschwister, auch nach Auflösung der Ehe. -/
  siblingSpouse : Evidence := .no
  /-- Nr. 1: Geschwister des Ehegatten oder Lebenspartners, auch nach Auflösung der Ehe. -/
  spouseSibling : Evidence := .no
  /-- Nr. 1 Buchstabe b: Pflegeeltern und Pflegekinder. -/
  fosterParentOrChild : Evidence := .no
  /-- Nr. 2 und 3: Die Stellung besteht nach deutschem Recht. -/
  germanLaw : Evidence := .no
  /-- Nr. 2 Buchstabe a: Beamter oder Richter. -/
  civilServantOrJudge : Evidence := .no
  /-- Nr. 2 Buchstabe b: sonstiges öffentlich-rechtliches Amtsverhältnis. -/
  publicOfficeRelation : Evidence := .no
  /-- Nr. 2 Buchstabe c: bestellt, Aufgaben der öffentlichen Verwaltung wahrzunehmen. -/
  appointedForAdministration : Evidence := .no
  /-- Nr. 2a Buchstabe a: Mitglied von Kommission, Zentralbank, Rechnungshof oder Gericht der Union. -/
  euInstitutionMember : Evidence := .no
  /-- Nr. 2a Buchstabe b: Beamter oder Bediensteter der Union oder ihrer Einrichtung. -/
  euStaff : Evidence := .no
  /-- Nr. 2a Buchstabe c: mit Unionsaufgaben beauftragt. -/
  euCommissioned : Evidence := .no
  /-- Nr. 3: Berufsrichter. -/
  professionalJudge : Evidence := .no
  /-- Nr. 3: ehrenamtlicher Richter. -/
  honoraryJudge : Evidence := .no
  /-- Nr. 4 Buchstabe a: bei einer Stelle beschäftigt oder tätig, die Verwaltungsaufgaben wahrnimmt. -/
  employedAtAdministration : Evidence := .no
  /-- Nr. 4 Buchstabe b: bei einem Betrieb beschäftigt oder tätig, der Verwaltungsaufgaben ausführt. -/
  employedAtContractor : Evidence := .no
  /-- Nr. 4: auf Grund eines Gesetzes förmlich zur gewissenhaften Erfüllung verpflichtet. -/
  formallyObligated : Evidence := .no
  /-- Nr. 5, Abs. 2: Die Handlung verwirklicht den Tatbestand eines Strafgesetzes. -/
  realisesOffence : Evidence := .no
  /-- Nr. 6: Versuch. -/
  attempt : Evidence := .no
  /-- Nr. 6: Vollendung. -/
  completion : Evidence := .no
  /-- Nr. 7: Behörde im engeren Sinn. -/
  authority : Evidence := .no
  /-- Nr. 7: Gericht. -/
  court : Evidence := .no
  /-- Nr. 8: Maßregel der Besserung und Sicherung. -/
  reformMeasure : Evidence := .no
  /-- Nr. 8: Einziehung. -/
  confiscation : Evidence := .no
  /-- Nr. 8: Unbrauchbarmachung. -/
  renderingUnusable : Evidence := .no
  /-- Nr. 9: Gegenleistung. -/
  consideration : Evidence := .no
  /-- Nr. 9: Die Gegenleistung besteht in einem Vermögensvorteil. -/
  pecuniaryAdvantage : Evidence := .no
  /-- Abs. 2: Der Tatbestand setzt hinsichtlich der Handlung Vorsatz voraus. -/
  intentRequiredForAct : Evidence := .no
  /-- Abs. 2: Hinsichtlich der besonderen Folge genügt Fahrlässigkeit. -/
  negligenceSufficesForConsequence : Evidence := .no
  /-- Abs. 3: in Schriften, Ton- oder Bildträgern, Datenspeichern, Abbildungen oder anderen Verkörperungen enthalten. -/
  embodied : Evidence := .no
  /-- Abs. 3: unabhängig von einer Speicherung mittels Informations- oder Kommunikationstechnik übertragen. -/
  transmitted : Evidence := .no
  deriving Repr

def Subject.f (s : Subject) (label : String) (e : Evidence) (src : String) : Guard := .fact label e [src]

def Subject.youthApplies (s : Subject) : Guard := .all [
  s.f "Die Tat ist von einem Jugendlichen oder Heranwachsenden begangen" s.youthOrYoungAdult youthSource,
  .deny (s.f "Das Jugendgerichtsgesetz bestimmt etwas anderes" s.jggDeviates youthSource)]

def Subject.relative (s : Subject) : Guard := .any [
  s.f "Verwandter gerader Linie" s.directLineKin relativeSource,
  s.f "Verschwägerter gerader Linie" s.directLineInLaw relativeSource,
  s.f "Ehegatte" s.spouse relativeSource,
  s.f "Lebenspartner" s.civilPartner relativeSource,
  s.f "Verlobter" s.fiance relativeSource,
  s.f "Geschwister" s.sibling relativeSource,
  s.f "Ehegatte oder Lebenspartner der Geschwister" s.siblingSpouse relativeSource,
  s.f "Geschwister des Ehegatten oder Lebenspartners" s.spouseSibling relativeSource,
  s.f "Pflegeeltern oder Pflegekind" s.fosterParentOrChild relativeSource]

def Subject.publicOfficial (s : Subject) : Guard := .all [
  s.f "Die Stellung besteht nach deutschem Recht" s.germanLaw officialSource,
  .any [
    s.f "Beamter oder Richter" s.civilServantOrJudge officialSource,
    s.f "Sonstiges öffentlich-rechtliches Amtsverhältnis" s.publicOfficeRelation officialSource,
    s.f "Zur Wahrnehmung von Aufgaben der öffentlichen Verwaltung bestellt" s.appointedForAdministration officialSource]]

def Subject.euOfficial (s : Subject) : Guard := .any [
  s.f "Mitglied eines Organs der Europäischen Union" s.euInstitutionMember euOfficialSource,
  s.f "Beamter oder Bediensteter der Europäischen Union" s.euStaff euOfficialSource,
  s.f "Mit Aufgaben der Europäischen Union beauftragt" s.euCommissioned euOfficialSource]

def Subject.judge (s : Subject) : Guard := .all [
  s.f "Die Stellung besteht nach deutschem Recht" s.germanLaw judgeSource,
  .any [s.f "Berufsrichter" s.professionalJudge judgeSource,
        s.f "Ehrenamtlicher Richter" s.honoraryJudge judgeSource]]

def Subject.obligated (s : Subject) : Guard := .all [
  .deny (s.publicOfficial),
  .any [s.f "Bei einer Stelle mit Verwaltungsaufgaben beschäftigt oder tätig" s.employedAtAdministration obligatedSource,
        s.f "Bei einem Betrieb für Verwaltungsaufgaben beschäftigt oder tätig" s.employedAtContractor obligatedSource],
  s.f "Auf Grund eines Gesetzes förmlich verpflichtet" s.formallyObligated obligatedSource]

def Subject.unlawfulAct (s : Subject) : Guard :=
  s.f "Die Tat verwirklicht den Tatbestand eines Strafgesetzes" s.realisesOffence unlawfulActSource

def Subject.undertaking (s : Subject) : Guard := .any [
  s.f "Versuch" s.attempt undertakingSource,
  s.f "Vollendung" s.completion undertakingSource]

def Subject.authorityIncludingCourt (s : Subject) : Guard := .any [
  s.f "Behörde" s.authority authoritySource,
  s.f "Gericht" s.court authoritySource]

def Subject.measure (s : Subject) : Guard := .any [
  s.f "Maßregel der Besserung und Sicherung" s.reformMeasure measureSource,
  s.f "Einziehung" s.confiscation measureSource,
  s.f "Unbrauchbarmachung" s.renderingUnusable measureSource]

def Subject.pay (s : Subject) : Guard := .all [
  s.f "Gegenleistung" s.consideration considerationSource,
  s.f "Die Gegenleistung besteht in einem Vermögensvorteil" s.pecuniaryAdvantage considerationSource]

def Subject.intentional (s : Subject) : Guard := .all [
  s.f "Die Tat verwirklicht einen gesetzlichen Tatbestand" s.realisesOffence intentSource,
  s.f "Der Tatbestand setzt hinsichtlich der Handlung Vorsatz voraus" s.intentRequiredForAct intentSource,
  s.f "Hinsichtlich der besonderen Folge genügt Fahrlässigkeit" s.negligenceSufficesForConsequence intentSource]

def Subject.content (s : Subject) : Guard := .any [
  s.f "In Schriften, Trägern, Datenspeichern, Abbildungen oder anderen Verkörperungen enthalten" s.embodied contentSource,
  s.f "Unabhängig von einer Speicherung mittels Informations- oder Kommunikationstechnik übertragen" s.transmitted contentSource]

def Subject.findings (s : Subject) : List (Branch String) :=
  let f := fun (id : String) (src : String) (text : String) (g : Guard) =>
    (⟨id, [src], s.actor, text, g, none⟩ : Branch String)
  [f "stgb-10" youthSource "Das StGB gilt für die Tat des Jugendlichen oder Heranwachsenden, weil das JGG nichts anderes bestimmt" s.youthApplies,
   f "stgb-11-1-1" relativeSource "Die Person ist Angehöriger" s.relative,
   f "stgb-11-1-2" officialSource "Die Person ist Amtsträger" s.publicOfficial,
   f "stgb-11-1-2a" euOfficialSource "Die Person ist Europäischer Amtsträger" s.euOfficial,
   f "stgb-11-1-3" judgeSource "Die Person ist Richter" s.judge,
   f "stgb-11-1-4" obligatedSource "Die Person ist für den öffentlichen Dienst besonders Verpflichteter" s.obligated,
   f "stgb-11-1-5" unlawfulActSource "Die Tat ist eine rechtswidrige Tat" s.unlawfulAct,
   f "stgb-11-1-6" undertakingSource "Es liegt ein Unternehmen der Tat vor" s.undertaking,
   f "stgb-11-1-7" authoritySource "Die Stelle ist eine Behörde im Sinne des StGB" s.authorityIncludingCourt,
   f "stgb-11-1-8" measureSource "Die Rechtsfolge ist eine Maßnahme" s.measure,
   f "stgb-11-1-9" considerationSource "Die Leistung ist ein Entgelt" s.pay,
   f "stgb-11-2" intentSource "Die Tat ist vorsätzlich im Sinne des StGB" s.intentional,
   f "stgb-11-3" contentSource "Der Gegenstand ist ein Inhalt im Sinne des StGB" s.content]

namespace Examples

def youth : Subject := { actor := "Siebzehnjähriger", youthOrYoungAdult := .yes }

theorem statute_applies_to_young_offenders_unless_juvenile_law_deviates :
    youth.youthApplies.established ∧
    ({ youth with jggDeviates := .yes } : Subject).youthApplies.established false ∧
    ¬ ({ actor := "Erwachsener" } : Subject).youthApplies.established := by decide

theorem fiance_is_relative_but_cohabitant_is_not :
    ({ actor := "Verlobte", fiance := .yes } : Subject).relative.established ∧
    ({ actor := "Lebensgefährte" } : Subject).relative.established false := by decide

theorem dissolved_marriage_keeps_sibling_in_law_but_not_former_spouse :
    ({ actor := "Frühere Schwägerin", siblingSpouse := .yes } : Subject).relative.established ∧
    ({ actor := "Geschiedener Ehegatte" } : Subject).relative.established false := by decide

theorem foster_parents_are_relatives :
    ({ actor := "Pflegemutter", fosterParentOrChild := .yes } : Subject).relative.established := by decide

theorem official_needs_german_law_and_obligated_person_is_not_official :
    ({ actor := "Beamter", germanLaw := .yes, civilServantOrJudge := .yes } : Subject).publicOfficial.established ∧
    ({ actor := "Ausländischer Beamter", civilServantOrJudge := .yes } : Subject).publicOfficial.established false ∧
    ({ actor := "Beschäftigter", employedAtContractor := .yes, formallyObligated := .yes } : Subject).obligated.established ∧
    ({ actor := "Beamter", germanLaw := .yes, civilServantOrJudge := .yes,
       employedAtAdministration := .yes, formallyObligated := .yes } : Subject).obligated.established false := by decide

theorem attempt_and_completion_are_both_an_undertaking :
    ({ actor := "Täter", attempt := .yes } : Subject).undertaking.established ∧
    ({ actor := "Täter", completion := .yes } : Subject).undertaking.established ∧
    ({ actor := "Täter" } : Subject).undertaking.established false := by decide

theorem negligent_consequence_keeps_the_act_intentional :
    ({ actor := "Täter", realisesOffence := .yes, intentRequiredForAct := .yes,
       negligenceSufficesForConsequence := .yes } : Subject).intentional.established ∧
    ({ actor := "Täter", realisesOffence := .yes, negligenceSufficesForConsequence := .yes } : Subject).intentional.established false := by decide

theorem only_penal_offences_are_unlawful_acts :
    ({ actor := "Täter", realisesOffence := .yes } : Subject).unlawfulAct.established ∧
    ({ actor := "Täter" } : Subject).unlawfulAct.established false := by decide

theorem court_measure_consideration_and_content_definitions :
    ({ actor := "Gericht", court := .yes } : Subject).authorityIncludingCourt.established ∧
    ({ actor := "Gericht", confiscation := .yes } : Subject).measure.established ∧
    ({ actor := "Empfänger", consideration := .yes, pecuniaryAdvantage := .yes } : Subject).pay.established ∧
    ({ actor := "Empfänger", consideration := .yes } : Subject).pay.established false ∧
    ({ actor := "Übertragung", transmitted := .yes } : Subject).content.established ∧
    ({ actor := "Vortrag" } : Subject).content.established false := by decide

private def demo (id description : String) (s : Subject) : PackageCase :=
  ⟨"stgb-" ++ id, description, s.findings, none, [],
    ["Die Tatsachen zu Stellung, Beziehung, Tat und Gegenstand sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "10-youth" "Ein Siebzehnjähriger begeht eine Tat; das JGG weicht nicht ab." youth,
  demo "10-jgg-deviates" "Das JGG bestimmt für den Punkt etwas anderes; das StGB gilt insoweit nicht." { youth with jggDeviates := .yes },
  demo "11-1-1-fiance" "Der Täter ist mit dem Opfer verlobt; er ist Angehöriger." { actor := "Verlobter", fiance := .yes },
  demo "11-1-1-cohabitant" "Der Täter lebt nur unverheiratet mit dem Opfer zusammen; er ist kein Angehöriger." { actor := "Lebensgefährte" },
  demo "11-1-1-foster" "Pflegeeltern und Pflegekind sind Angehörige." { actor := "Pflegevater", fosterParentOrChild := .yes },
  demo "11-1-1-sibling-in-law-dissolved" "Die Ehe, die die Schwägerschaft begründet hat, ist aufgelöst; die frühere Ehegattin des Bruders bleibt Angehörige." { actor := "Frühere Schwägerin", siblingSpouse := .yes },
  demo "11-1-1-former-spouse" "Der frühere Ehegatte nach der Scheidung ist kein Angehöriger." { actor := "Geschiedener Ehegatte" },
  demo "11-1-2-civil-servant" "Ein Beamter nach deutschem Recht ist Amtsträger." { actor := "Beamter", germanLaw := .yes, civilServantOrJudge := .yes },
  demo "11-1-2-foreign-official" "Ein Beamter eines fremden Staates ist nach deutschem Recht kein Amtsträger." { actor := "Ausländischer Beamter", civilServantOrJudge := .yes },
  demo "11-1-2a-eu-staff" "Ein Bediensteter der Europäischen Union ist Europäischer Amtsträger." { actor := "EU-Bediensteter", euStaff := .yes },
  demo "11-1-3-honorary-judge" "Ein ehrenamtlicher Richter nach deutschem Recht ist Richter und Amtsträger." { actor := "Schöffe", germanLaw := .yes, honoraryJudge := .yes, civilServantOrJudge := .yes },
  demo "11-1-4-obligated" "Ein förmlich verpflichteter Mitarbeiter eines beauftragten Betriebs ist besonders Verpflichteter." { actor := "Mitarbeiter des Betriebs", employedAtContractor := .yes, formallyObligated := .yes },
  demo "11-1-4-not-obligated" "Ein Beschäftigter ohne förmliche Verpflichtung ist kein besonders Verpflichteter." { actor := "Beschäftigter", employedAtContractor := .yes },
  demo "11-1-5-6-attempt" "Der Versuch einer strafbaren Tat ist rechtswidrige Tat und Unternehmen." { actor := "Täter", realisesOffence := .yes, attempt := .yes },
  demo "11-1-5-6-regulatory" "Ein bloßer Ordnungsverstoß ist keine rechtswidrige Tat und kein Unternehmen." { actor := "Täter" },
  demo "11-1-7-8-court" "Ein Gericht gilt als Behörde; die Einziehung ist eine Maßnahme." { actor := "Gericht", court := .yes, confiscation := .yes },
  demo "11-1-9-payment" "Eine Zahlung ist als Gegenleistung ein Entgelt." { actor := "Zahlungsempfänger", consideration := .yes, pecuniaryAdvantage := .yes },
  demo "11-1-9-immaterial" "Eine Gegenleistung ohne Vermögensvorteil ist kein Entgelt." { actor := "Empfänger", consideration := .yes },
  demo "11-2-qualified" "Vorsatz hinsichtlich der Handlung, Fahrlässigkeit hinsichtlich der schweren Folge: die Tat ist vorsätzlich." { actor := "Täter", realisesOffence := .yes, intentRequiredForAct := .yes, negligenceSufficesForConsequence := .yes },
  demo "11-2-negligent" "Der Tatbestand genügt schon bei fahrlässiger Handlung; die Tat ist nicht vorsätzlich im Sinne des § 11." { actor := "Täter", realisesOffence := .yes, negligenceSufficesForConsequence := .yes },
  demo "11-3-transmitted" "Ein Livestream ohne Speicherung ist ein Inhalt." { actor := "Übertragung", transmitted := .yes },
  demo "11-3-none" "Ein bloß mündlicher Vortrag ohne Verkörperung oder Übertragung ist kein Inhalt." { actor := "Vortrag" }
]

end Examples

def package : Package := ⟨"definitions","Sondervorschriften für Jugendliche und Personen- und Sachbegriffe nach §§ 10, 11 StGB",Examples.cases⟩

end GermanLegalLean.StGB.Definitions
