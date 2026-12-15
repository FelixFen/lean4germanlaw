import GermanLegalLean.Statutes.StGB.Package

namespace GermanLegalLean.StGB.PersonalConcepts

open GermanLegalLean.BGB

/-- Aussagenkennungen der Quellenakte `stgb-personal-concepts`. -/
def youthLawSource := "stgb.10.1.juvenile-and-young-adult-law-via-jgg"
def relativeCatalogueSource := "stgb.11.1.1.a.relative-catalogue"
def fosterRelativeSource := "stgb.11.1.1.b.foster-parents-and-foster-children"
def officialCivilServantSource := "stgb.11.1.2.a.civil-servant-or-judge-under-german-law"
def officialPublicLawRelationSource := "stgb.11.1.2.b.other-public-law-service-relation"
def officialAppointedSource := "stgb.11.1.2.c.appointed-to-perform-public-admin-tasks"
def europeanMemberSource := "stgb.11.1.2a.a.member-of-eu-institution"
def europeanEmployeeSource := "stgb.11.1.2a.b.eu-official-or-employee"
def europeanCommissionedSource := "stgb.11.1.2a.c.commissioned-with-eu-tasks"
def judgeSource := "stgb.11.1.3.professional-or-volunteer-judge"
def speciallyObligatedAuthoritySource := "stgb.11.1.4.a.specially-obligated-at-authority-or-public-body"
def speciallyObligatedBodySource := "stgb.11.1.4.b.specially-obligated-via-intermediary-body"
def unlawfulActSource := "stgb.11.1.5.unlawful-act-realizes-statutory-elements"
def undertakingSource := "stgb.11.1.6.undertaking-attempt-or-completion"
def courtAuthoritySource := "stgb.11.1.7.court-is-also-authority"
def measureSource := "stgb.11.1.8.measure-forfeiture-and-rendering-unusable"
def remunerationSource := "stgb.11.1.9.remuneration-as-asset-advantage"
def intentSource := "stgb.11.2.intent-despite-negligence-as-to-special-consequence"
def contentsSource := "stgb.11.3.contents-in-carriers-or-transmitted"

structure Facts where
  personSubject : String := "Person P"
  actSubject : String := "Tat T"
  actAt : Tick := 10
  asOf : Tick := 20
  /-- Vollendete Lebensjahre zur Tatzeit; `none` hält die Altersgruppe des
      § 10 offen, statt sie aus dem Fehlen einer Feststellung abzuleiten. -/
  ageYears : Option Nat := none
  juvenileLawOtherwiseDetermined : Evidence := .unknown
  relativeDirectLine : Evidence := .unknown
  spouseOrPartner : Evidence := .unknown
  fiance : Evidence := .unknown
  sibling : Evidence := .unknown
  siblingSpouseOrPartner : Evidence := .unknown
  spousePartnerSibling : Evidence := .unknown
  marriagePartnershipEnded : Evidence := .unknown
  kinshipOrInLawExtinct : Evidence := .unknown
  fosterParent : Evidence := .unknown
  fosterChild : Evidence := .unknown
  civilServantOrJudge : Evidence := .unknown
  otherPublicLawServiceRelation : Evidence := .unknown
  appointedForPublicAdmin : Evidence := .unknown
  euInstitutionMember : Evidence := .unknown
  euOfficialOrEmployee : Evidence := .unknown
  euTasksCommissioned : Evidence := .unknown
  professionalJudge : Evidence := .unknown
  voluntaryJudge : Evidence := .unknown
  notOfficial : Evidence := .unknown
  employedAtAuthorityOrPublicBody : Evidence := .unknown
  employedViaBodyForAuthority : Evidence := .unknown
  formallyObligatedByLaw : Evidence := .unknown
  realizesCriminalStatuteElements : Evidence := .unknown
  attempt : Evidence := .unknown
  completion : Evidence := .unknown
  isCourt : Evidence := .unknown
  isMeasureOfReformOrSecurity : Evidence := .unknown
  isForfeiture : Evidence := .unknown
  isRenderingUnusable : Evidence := .unknown
  considerationInAssetAdvantage : Evidence := .unknown
  actIntentRequired : Evidence := .unknown
  specialConsequenceCausedByAct : Evidence := .unknown
  negligenceSufficientForSpecialConsequence : Evidence := .unknown
  contentInWriting : Evidence := .unknown
  contentOnSoundOrImageCarrier : Evidence := .unknown
  contentInDataStorage : Evidence := .unknown
  contentInPicture : Evidence := .unknown
  contentInOtherEmbodiment : Evidence := .unknown
  contentTransmittedWithoutStorageViaICT : Evidence := .unknown
  deriving Repr

inductive Outcome where
  | jggOtherwisePrevails
  | stgbAppliesToYouthUnlessOtherwise
  | relativeDirectLine
  | relativeSpouseOrPartner
  | relativeFiance
  | relativeSibling
  | relativeSiblingSpouseOrPartner
  | relativeSpousePartnerSibling
  | relativeDespiteEndedRelationship
  | fosterParentRelative
  | fosterChildRelative
  | officialCivilServantOrJudge
  | officialOtherPublicLawRelation
  | officialAppointedForPublicAdmin
  | europeanOfficialInstitutionMember
  | europeanOfficialOrEmployee
  | europeanOfficialCommissioned
  | judgeProfessionalOrVolunteer
  | speciallyObligatedAtAuthority
  | speciallyObligatedViaBody
  | unlawfulActDefinedByElements
  | undertakingAttemptOrCompletion
  | courtIsAuthority
  | measureDefined
  | remunerationDefined
  | intentExtendedToSpecialConsequence
  | contentDefined
  deriving Repr

def Outcome.text : Outcome → String
  | .jggOtherwisePrevails =>
      "Für Taten von Jugendlichen und Heranwachsenden gilt das StGB nur, soweit im Jugendgerichtsgesetz nichts anderes bestimmt ist; das Jugendgerichtsgesetz bestimmt hier etwas anderes (§ 10)."
  | .stgbAppliesToYouthUnlessOtherwise =>
      "Für Taten von Jugendlichen und Heranwachsenden gilt das StGB, soweit im Jugendgerichtsgesetz nichts anderes bestimmt ist; eine abweichende Bestimmung ist nicht festgestellt (§ 10)."
  | .relativeDirectLine =>
      "Angehöriger: Verwandte und Verschwägerte gerader Linie (§ 11 Abs. 1 Nr. 1a)."
  | .relativeSpouseOrPartner =>
      "Angehöriger: Ehegatte oder Lebenspartner (§ 11 Abs. 1 Nr. 1a)."
  | .relativeFiance =>
      "Angehöriger: Verlobte (§ 11 Abs. 1 Nr. 1a)."
  | .relativeSibling =>
      "Angehöriger: Geschwister (§ 11 Abs. 1 Nr. 1a)."
  | .relativeSiblingSpouseOrPartner =>
      "Angehöriger: Ehegatten oder Lebenspartner der Geschwister (§ 11 Abs. 1 Nr. 1a)."
  | .relativeSpousePartnerSibling =>
      "Angehöriger: Geschwister der Ehegatten oder Lebenspartner (§ 11 Abs. 1 Nr. 1a)."
  | .relativeDespiteEndedRelationship =>
      "Angehöriger bleibt es auch dann, wenn die Ehe oder Lebenspartnerschaft, welche die Beziehung begründet hat, nicht mehr besteht, oder wenn die Verwandtschaft oder Schwägerschaft erloschen ist (§ 11 Abs. 1 Nr. 1a)."
  | .fosterParentRelative =>
      "Angehöriger: Pflegeeltern (§ 11 Abs. 1 Nr. 1b)."
  | .fosterChildRelative =>
      "Angehöriger: Pflegekinder (§ 11 Abs. 1 Nr. 1b)."
  | .officialCivilServantOrJudge =>
      "Amtsträger: Beamter oder Richter nach deutschem Recht (§ 11 Abs. 1 Nr. 2a)."
  | .officialOtherPublicLawRelation =>
      "Amtsträger: sonstiges öffentlich-rechtliches Amtsverhältnis (§ 11 Abs. 1 Nr. 2b)."
  | .officialAppointedForPublicAdmin =>
      "Amtsträger: sonst dazu bestellt, Aufgaben der öffentlichen Verwaltung wahrzunehmen (§ 11 Abs. 1 Nr. 2c)."
  | .europeanOfficialInstitutionMember =>
      "Europäischer Amtsträger: Mitglied einer aufgeführten Institution der Europäischen Union (§ 11 Abs. 1 Nr. 2aa)."
  | .europeanOfficialOrEmployee =>
      "Europäischer Amtsträger: Beamter oder sonstiger Bediensteter der Europäischen Union oder einer EU-Einrichtung (§ 11 Abs. 1 Nr. 2ab)."
  | .europeanOfficialCommissioned =>
      "Europäischer Amtsträger: mit Wahrnehmung von Aufgaben der Europäischen Union oder einer EU-Einrichtung beauftragt (§ 11 Abs. 1 Nr. 2ac)."
  | .judgeProfessionalOrVolunteer =>
      "Richter: Berufsrichter oder ehrenamtlicher Richter nach deutschem Recht (§ 11 Abs. 1 Nr. 3)."
  | .speciallyObligatedAtAuthority =>
      "Für den öffentlichen Dienst besonders Verpflichteter: ohne Amtsträger zu sein, bei Behörde oder sonstiger Stelle der öffentlichen Verwaltung beschäftigt oder tätig und förmlich verpflichtet (§ 11 Abs. 1 Nr. 4a)."
  | .speciallyObligatedViaBody =>
      "Für den öffentlichen Dienst besonders Verpflichteter: über Verband, Zusammenschluss, Betrieb oder Unternehmen für eine Behörde tätig und förmlich verpflichtet (§ 11 Abs. 1 Nr. 4b)."
  | .unlawfulActDefinedByElements =>
      "Rechtswidrige Tat im Sinne des § 11 Abs. 1 Nr. 5 ist nur eine solche, die den Tatbestand eines Strafgesetzes verwirklicht."
  | .undertakingAttemptOrCompletion =>
      "Unternehmen einer Tat: deren Versuch und deren Vollendung (§ 11 Abs. 1 Nr. 6)."
  | .courtIsAuthority =>
      "Behörde im Sinne des § 11 Abs. 1 Nr. 7 ist auch ein Gericht."
  | .measureDefined =>
      "Maßnahme im Sinne des § 11 Abs. 1 Nr. 8: jede Maßregel der Besserung und Sicherung, die Einziehung und die Unbrauchbarmachung."
  | .remunerationDefined =>
      "Entgelt im Sinne des § 11 Abs. 1 Nr. 9 ist jede in einem Vermögensvorteil bestehende Gegenleistung."
  | .intentExtendedToSpecialConsequence =>
      "Vorsätzlich ist eine Tat auch dann, wenn sie einen Tatbestand verwirklicht, der hinsichtlich der Handlung Vorsatz, hinsichtlich einer dadurch verursachten besonderen Folge aber Fahrlässigkeit genügen lässt (§ 11 Abs. 2)."
  | .contentDefined =>
      "Inhalte im Sinne der auf § 11 Abs. 3 verweisenden Vorschriften sind die in Verkörperungen enthaltenen oder unabhängig von Speicherung mittels Informations- oder Kommunikationstechnik übertragenen Inhalte (§ 11 Abs. 3)."

/-- Altersband der Jugendlichen: 14 bis unter 18 vollendete Jahre. Die
    Altersgrenzen stehen nicht in § 10, sondern in den JGG-Begriffen, auf
    die § 10 verweist. -/
def juvenileAgeGuard (facts : Facts) : Guard :=
  minMeasureGuard "Die Person ist Jugendlicher (14 bis unter 18 Jahre)"
    facts.ageYears (fun years => decide (14 ≤ years ∧ years < 18)) [youthLawSource]

/-- Altersband der Heranwachsenden: 18 bis unter 21 vollendete Jahre. -/
def youngAdultAgeGuard (facts : Facts) : Guard :=
  minMeasureGuard "Die Person ist Heranwachsender (18 bis unter 21 Jahre)"
    facts.ageYears (fun years => decide (18 ≤ years ∧ years < 21)) [youthLawSource]

def youthAgeGuard (facts : Facts) : Guard :=
  .any [juvenileAgeGuard facts, youngAdultAgeGuard facts]

def jggPrevailsRule (facts : Facts) : Branch Outcome :=
  ⟨"jgg-otherwise-prevails-for-youth", [youthLawSource], facts.actSubject, .jggOtherwisePrevails,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf, youthAgeGuard facts,
      .fact "Im Jugendgerichtsgesetz ist für diese Tat etwas anderes bestimmt"
        facts.juvenileLawOtherwiseDetermined [youthLawSource]], some facts.actAt⟩

def stgbAppliesToYouthRule (facts : Facts) : Branch Outcome :=
  ⟨"stgb-applies-to-youth-unless-otherwise", [youthLawSource], facts.actSubject, .stgbAppliesToYouthUnlessOtherwise,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf, youthAgeGuard facts,
      .deny (.fact "Im Jugendgerichtsgesetz ist für diese Tat etwas anderes bestimmt"
        facts.juvenileLawOtherwiseDetermined [youthLawSource])], some facts.actAt⟩

def relativeDirectLineRule (facts : Facts) : Branch Outcome :=
  ⟨"relative-direct-line", [relativeCatalogueSource], facts.personSubject, .relativeDirectLine,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      .fact "Die Person ist Verwandte oder Verschwägerte gerader Linie"
        facts.relativeDirectLine [relativeCatalogueSource]], some facts.actAt⟩

def relativeSpouseOrPartnerRule (facts : Facts) : Branch Outcome :=
  ⟨"relative-spouse-or-partner", [relativeCatalogueSource], facts.personSubject, .relativeSpouseOrPartner,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      .fact "Die Person ist Ehegatte oder Lebenspartner"
        facts.spouseOrPartner [relativeCatalogueSource]], some facts.actAt⟩

def relativeFianceRule (facts : Facts) : Branch Outcome :=
  ⟨"relative-fiance", [relativeCatalogueSource], facts.personSubject, .relativeFiance,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      .fact "Die Person ist Verlobte"
        facts.fiance [relativeCatalogueSource]], some facts.actAt⟩

def relativeSiblingRule (facts : Facts) : Branch Outcome :=
  ⟨"relative-sibling", [relativeCatalogueSource], facts.personSubject, .relativeSibling,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      .fact "Die Person ist Geschwister"
        facts.sibling [relativeCatalogueSource]], some facts.actAt⟩

def relativeSiblingSpouseOrPartnerRule (facts : Facts) : Branch Outcome :=
  ⟨"relative-siblings-spouse-or-partner", [relativeCatalogueSource], facts.personSubject, .relativeSiblingSpouseOrPartner,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      .fact "Die Person ist Ehegatte oder Lebenspartner der Geschwister"
        facts.siblingSpouseOrPartner [relativeCatalogueSource]], some facts.actAt⟩

def relativeSpousePartnerSiblingRule (facts : Facts) : Branch Outcome :=
  ⟨"relative-spouse-partners-sibling", [relativeCatalogueSource], facts.personSubject, .relativeSpousePartnerSibling,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      .fact "Die Person ist Geschwister der Ehegatten oder Lebenspartner"
        facts.spousePartnerSibling [relativeCatalogueSource]], some facts.actAt⟩

def relativeDespiteEndedRule (facts : Facts) : Branch Outcome :=
  ⟨"relative-despite-ended-relationship", [relativeCatalogueSource], facts.personSubject, .relativeDespiteEndedRelationship,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      .any [.fact "Die Ehe oder Lebenspartnerschaft, welche die Beziehung begründet hat, besteht nicht mehr"
          facts.marriagePartnershipEnded [relativeCatalogueSource],
        .fact "Die Verwandtschaft oder Schwägerschaft ist erloschen"
          facts.kinshipOrInLawExtinct [relativeCatalogueSource]]], some facts.actAt⟩

def fosterParentRule (facts : Facts) : Branch Outcome :=
  ⟨"relative-foster-parent", [fosterRelativeSource], facts.personSubject, .fosterParentRelative,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      .fact "Die Person ist Pflegeelternteil"
        facts.fosterParent [fosterRelativeSource]], some facts.actAt⟩

def fosterChildRule (facts : Facts) : Branch Outcome :=
  ⟨"relative-foster-child", [fosterRelativeSource], facts.personSubject, .fosterChildRelative,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      .fact "Die Person ist Pflegekind"
        facts.fosterChild [fosterRelativeSource]], some facts.actAt⟩

def officialCivilServantOrJudgeRule (facts : Facts) : Branch Outcome :=
  ⟨"official-civil-servant-or-judge", [officialCivilServantSource], facts.personSubject, .officialCivilServantOrJudge,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      .fact "Die Person ist nach deutschem Recht Beamter oder Richter"
        facts.civilServantOrJudge [officialCivilServantSource]], some facts.actAt⟩

def officialOtherPublicLawRelationRule (facts : Facts) : Branch Outcome :=
  ⟨"official-other-public-law-relation", [officialPublicLawRelationSource], facts.personSubject, .officialOtherPublicLawRelation,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      .fact "Die Person steht in einem sonstigen öffentlich-rechtlichen Amtsverhältnis"
        facts.otherPublicLawServiceRelation [officialPublicLawRelationSource]], some facts.actAt⟩

def officialAppointedRule (facts : Facts) : Branch Outcome :=
  ⟨"official-appointed-for-public-admin-tasks", [officialAppointedSource], facts.personSubject, .officialAppointedForPublicAdmin,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      .fact "Die Person ist sonst dazu bestellt, Aufgaben der öffentlichen Verwaltung wahrzunehmen"
        facts.appointedForPublicAdmin [officialAppointedSource]], some facts.actAt⟩

def europeanMemberRule (facts : Facts) : Branch Outcome :=
  ⟨"european-official-institution-member", [europeanMemberSource], facts.personSubject, .europeanOfficialInstitutionMember,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      .fact "Die Person ist Mitglied der Europäischen Kommission, der Europäischen Zentralbank, des Rechnungshofs oder eines Gerichts der Europäischen Union"
        facts.euInstitutionMember [europeanMemberSource]], some facts.actAt⟩

def europeanEmployeeRule (facts : Facts) : Branch Outcome :=
  ⟨"european-official-or-employee", [europeanEmployeeSource], facts.personSubject, .europeanOfficialOrEmployee,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      .fact "Die Person ist Beamter oder sonstiger Bediensteter der Europäischen Union oder einer EU-Einrichtung"
        facts.euOfficialOrEmployee [europeanEmployeeSource]], some facts.actAt⟩

def europeanCommissionedRule (facts : Facts) : Branch Outcome :=
  ⟨"european-official-commissioned", [europeanCommissionedSource], facts.personSubject, .europeanOfficialCommissioned,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      .fact "Die Person ist mit der Wahrnehmung von Aufgaben der Europäischen Union oder einer EU-Einrichtung beauftragt"
        facts.euTasksCommissioned [europeanCommissionedSource]], some facts.actAt⟩

def judgeRule (facts : Facts) : Branch Outcome :=
  ⟨"judge-professional-or-volunteer", [judgeSource], facts.personSubject, .judgeProfessionalOrVolunteer,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      .any [.fact "Die Person ist Berufsrichter nach deutschem Recht" facts.professionalJudge [judgeSource],
        .fact "Die Person ist ehrenamtlicher Richter nach deutschem Recht" facts.voluntaryJudge [judgeSource]]], some facts.actAt⟩

def speciallyObligatedAtAuthorityRule (facts : Facts) : Branch Outcome :=
  ⟨"specially-obligated-at-authority", [speciallyObligatedAuthoritySource], facts.personSubject, .speciallyObligatedAtAuthority,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      .fact "Die Person ist ohne Amtsträger zu sein beschäftigt oder tätig"
        facts.notOfficial [speciallyObligatedAuthoritySource],
      .fact "Die Person ist bei einer Behörde oder sonstigen Stelle der öffentlichen Verwaltung beschäftigt oder tätig"
        facts.employedAtAuthorityOrPublicBody [speciallyObligatedAuthoritySource],
      .fact "Die Person ist zur gewissenhaften Erfüllung ihrer Obliegenheiten förmlich verpflichtet"
        facts.formallyObligatedByLaw [speciallyObligatedAuthoritySource]], some facts.actAt⟩

def speciallyObligatedViaBodyRule (facts : Facts) : Branch Outcome :=
  ⟨"specially-obligated-via-body", [speciallyObligatedBodySource], facts.personSubject, .speciallyObligatedViaBody,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      .fact "Die Person ist ohne Amtsträger zu sein beschäftigt oder tätig"
        facts.notOfficial [speciallyObligatedBodySource],
      .fact "Die Person ist bei einem Verband, Zusammenschluss, Betrieb oder Unternehmen für eine Behörde beschäftigt oder tätig"
        facts.employedViaBodyForAuthority [speciallyObligatedBodySource],
      .fact "Die Person ist zur gewissenhaften Erfüllung ihrer Obliegenheiten förmlich verpflichtet"
        facts.formallyObligatedByLaw [speciallyObligatedBodySource]], some facts.actAt⟩

def unlawfulActRule (facts : Facts) : Branch Outcome :=
  ⟨"unlawful-act-realizes-elements", [unlawfulActSource], facts.actSubject, .unlawfulActDefinedByElements,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      .fact "Die Tat verwirklicht den Tatbestand eines Strafgesetzes"
        facts.realizesCriminalStatuteElements [unlawfulActSource]], some facts.actAt⟩

def undertakingRule (facts : Facts) : Branch Outcome :=
  ⟨"undertaking-attempt-or-completion", [undertakingSource], facts.actSubject, .undertakingAttemptOrCompletion,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      .any [.fact "Es geht um den Versuch der Tat" facts.attempt [undertakingSource],
        .fact "Es geht um die Vollendung der Tat" facts.completion [undertakingSource]]], some facts.actAt⟩

def courtAuthorityRule (facts : Facts) : Branch Outcome :=
  ⟨"court-is-authority", [courtAuthoritySource], facts.personSubject, .courtIsAuthority,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      .fact "Die Stelle ist ein Gericht"
        facts.isCourt [courtAuthoritySource]], some facts.actAt⟩

def measureRule (facts : Facts) : Branch Outcome :=
  ⟨"measure-forfeiture-or-unusable", [measureSource], facts.actSubject, .measureDefined,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      .any [.fact "Es geht um eine Maßregel der Besserung und Sicherung" facts.isMeasureOfReformOrSecurity [measureSource],
        .fact "Es geht um die Einziehung" facts.isForfeiture [measureSource],
        .fact "Es geht um die Unbrauchbarmachung" facts.isRenderingUnusable [measureSource]]], some facts.actAt⟩

def remunerationRule (facts : Facts) : Branch Outcome :=
  ⟨"remuneration-in-asset-advantage", [remunerationSource], facts.actSubject, .remunerationDefined,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      .fact "Die Gegenleistung besteht in einem Vermögensvorteil"
        facts.considerationInAssetAdvantage [remunerationSource]], some facts.actAt⟩

def intentExtendedRule (facts : Facts) : Branch Outcome :=
  ⟨"intent-despite-negligence-for-special-consequence", [intentSource], facts.actSubject, .intentExtendedToSpecialConsequence,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      .fact "Die Tat verwirklicht einen gesetzlichen Tatbestand" facts.realizesCriminalStatuteElements [intentSource],
      .fact "Der Tatbestand setzt hinsichtlich der Handlung Vorsatz voraus" facts.actIntentRequired [intentSource],
      .fact "Die Tat hat eine besondere Folge verursacht" facts.specialConsequenceCausedByAct [intentSource],
      .fact "Der Tatbestand lässt hinsichtlich der besonderen Folge Fahrlässigkeit ausreichen"
        facts.negligenceSufficientForSpecialConsequence [intentSource]], some facts.actAt⟩

def contentsRule (facts : Facts) : Branch Outcome :=
  ⟨"content-in-carrier-or-transmitted", [contentsSource], facts.actSubject, .contentDefined,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      .any [.fact "Der Inhalt ist in einer Schrift enthalten" facts.contentInWriting [contentsSource],
        .fact "Der Inhalt ist auf einem Ton- oder Bildträger enthalten" facts.contentOnSoundOrImageCarrier [contentsSource],
        .fact "Der Inhalt ist in einem Datenspeicher enthalten" facts.contentInDataStorage [contentsSource],
        .fact "Der Inhalt ist in einer Abbildung enthalten" facts.contentInPicture [contentsSource],
        .fact "Der Inhalt ist in einer anderen Verkörperung enthalten" facts.contentInOtherEmbodiment [contentsSource],
        .fact "Der Inhalt wird unabhängig von einer Speicherung mittels Informations- oder Kommunikationstechnik übertragen"
          facts.contentTransmittedWithoutStorageViaICT [contentsSource]]], some facts.actAt⟩

def branches (facts : Facts) : List (Branch Outcome) := [
  jggPrevailsRule facts, stgbAppliesToYouthRule facts, relativeDirectLineRule facts, relativeSpouseOrPartnerRule facts,
  relativeFianceRule facts, relativeSiblingRule facts, relativeSiblingSpouseOrPartnerRule facts,
  relativeSpousePartnerSiblingRule facts, relativeDespiteEndedRule facts, fosterParentRule facts, fosterChildRule facts,
  officialCivilServantOrJudgeRule facts, officialOtherPublicLawRelationRule facts, officialAppointedRule facts,
  europeanMemberRule facts, europeanEmployeeRule facts, europeanCommissionedRule facts, judgeRule facts,
  speciallyObligatedAtAuthorityRule facts, speciallyObligatedViaBodyRule facts, unlawfulActRule facts,
  undertakingRule facts, courtAuthorityRule facts, measureRule facts, remunerationRule facts, intentExtendedRule facts,
  contentsRule facts ]

private def base : Facts := {
  ageYears := some 30
  juvenileLawOtherwiseDetermined := .no
  relativeDirectLine := .no
  spouseOrPartner := .no
  fiance := .no
  sibling := .no
  siblingSpouseOrPartner := .no
  spousePartnerSibling := .no
  marriagePartnershipEnded := .no
  kinshipOrInLawExtinct := .no
  fosterParent := .no
  fosterChild := .no
  civilServantOrJudge := .no
  otherPublicLawServiceRelation := .no
  appointedForPublicAdmin := .no
  euInstitutionMember := .no
  euOfficialOrEmployee := .no
  euTasksCommissioned := .no
  professionalJudge := .no
  voluntaryJudge := .no
  notOfficial := .no
  employedAtAuthorityOrPublicBody := .no
  employedViaBodyForAuthority := .no
  formallyObligatedByLaw := .no
  realizesCriminalStatuteElements := .no
  attempt := .no
  completion := .no
  isCourt := .no
  isMeasureOfReformOrSecurity := .no
  isForfeiture := .no
  isRenderingUnusable := .no
  considerationInAssetAdvantage := .no
  actIntentRequired := .no
  specialConsequenceCausedByAct := .no
  negligenceSufficientForSpecialConsequence := .no
  contentInWriting := .no
  contentOnSoundOrImageCarrier := .no
  contentInDataStorage := .no
  contentInPicture := .no
  contentInOtherEmbodiment := .no
  contentTransmittedWithoutStorageViaICT := .no }

private def openBranch (branch : Branch Outcome) : Bool :=
  !branch.supported && !branch.guard.established false

theorem youthLawCases :
    (jggPrevailsRule { base with ageYears := some 16, juvenileLawOtherwiseDetermined := .yes }).supported = true ∧
    (jggPrevailsRule { base with ageYears := some 14, juvenileLawOtherwiseDetermined := .yes }).supported = true ∧
    (stgbAppliesToYouthRule { base with ageYears := some 20, juvenileLawOtherwiseDetermined := .no }).supported = true ∧
    (stgbAppliesToYouthRule { base with ageYears := some 18, juvenileLawOtherwiseDetermined := .no }).supported = true ∧
    (jggPrevailsRule { base with ageYears := some 21, juvenileLawOtherwiseDetermined := .yes }).supported = false ∧
    (jggPrevailsRule { base with ageYears := some 21, juvenileLawOtherwiseDetermined := .yes }).guard.established false = true ∧
    (jggPrevailsRule { base with ageYears := some 13, juvenileLawOtherwiseDetermined := .yes }).supported = false ∧
    (stgbAppliesToYouthRule { base with ageYears := some 16, juvenileLawOtherwiseDetermined := .yes }).supported = false ∧
    openBranch (stgbAppliesToYouthRule { base with ageYears := none, juvenileLawOtherwiseDetermined := .unknown }) = true ∧
    openBranch (jggPrevailsRule { base with ageYears := none, juvenileLawOtherwiseDetermined := .unknown }) = true := by
  decide

theorem relativeAndOfficialCases :
    (relativeDirectLineRule { base with relativeDirectLine := .yes }).supported = true ∧
    (relativeSpouseOrPartnerRule { base with spouseOrPartner := .yes }).supported = true ∧
    (relativeDespiteEndedRule { base with spouseOrPartner := .yes, marriagePartnershipEnded := .yes }).supported = true ∧
    (relativeFianceRule { base with fiance := .yes }).supported = true ∧
    (relativeSiblingRule { base with sibling := .yes }).supported = true ∧
    (relativeSiblingSpouseOrPartnerRule { base with siblingSpouseOrPartner := .yes }).supported = true ∧
    (relativeSpousePartnerSiblingRule { base with spousePartnerSibling := .yes }).supported = true ∧
    (relativeSiblingRule { base with spouseOrPartner := .yes }).supported = false ∧
    openBranch (relativeSpouseOrPartnerRule { base with spouseOrPartner := .unknown }) = true ∧
    (fosterParentRule { base with fosterParent := .yes }).supported = true ∧
    (fosterChildRule { base with fosterChild := .yes }).supported = true ∧
    (officialCivilServantOrJudgeRule { base with civilServantOrJudge := .yes }).supported = true ∧
    (officialOtherPublicLawRelationRule { base with otherPublicLawServiceRelation := .yes }).supported = true ∧
    (officialAppointedRule { base with appointedForPublicAdmin := .yes }).supported = true ∧
    (europeanMemberRule { base with euInstitutionMember := .yes }).supported = true ∧
    (europeanEmployeeRule { base with euOfficialOrEmployee := .yes }).supported = true ∧
    (europeanCommissionedRule { base with euTasksCommissioned := .yes }).supported = true ∧
    (judgeRule { base with professionalJudge := .yes }).supported = true ∧
    (judgeRule { base with voluntaryJudge := .yes }).supported = true ∧
    (speciallyObligatedAtAuthorityRule { base with notOfficial := .yes, employedAtAuthorityOrPublicBody := .yes, formallyObligatedByLaw := .yes }).supported = true ∧
    (speciallyObligatedViaBodyRule { base with notOfficial := .yes, employedViaBodyForAuthority := .yes, formallyObligatedByLaw := .yes }).supported = true ∧
    (speciallyObligatedAtAuthorityRule { base with notOfficial := .no, employedAtAuthorityOrPublicBody := .yes, formallyObligatedByLaw := .yes }).supported = false ∧
    openBranch (speciallyObligatedViaBodyRule { base with notOfficial := .unknown, employedViaBodyForAuthority := .yes, formallyObligatedByLaw := .yes }) = true := by
  decide

theorem otherDefinitionsCases :
    (unlawfulActRule { base with realizesCriminalStatuteElements := .yes }).supported = true ∧
    (undertakingRule { base with attempt := .yes }).supported = true ∧
    (undertakingRule { base with completion := .yes }).supported = true ∧
    (courtAuthorityRule { base with isCourt := .yes }).supported = true ∧
    (measureRule { base with isForfeiture := .yes }).supported = true ∧
    (measureRule { base with isMeasureOfReformOrSecurity := .yes }).supported = true ∧
    (remunerationRule { base with considerationInAssetAdvantage := .yes }).supported = true ∧
    (intentExtendedRule { base with realizesCriminalStatuteElements := .yes, actIntentRequired := .yes, specialConsequenceCausedByAct := .yes, negligenceSufficientForSpecialConsequence := .yes }).supported = true ∧
    (intentExtendedRule { base with realizesCriminalStatuteElements := .yes, actIntentRequired := .yes, specialConsequenceCausedByAct := .yes, negligenceSufficientForSpecialConsequence := .no }).supported = false ∧
    (contentsRule { base with contentTransmittedWithoutStorageViaICT := .yes }).supported = true ∧
    (contentsRule { base with contentInWriting := .yes }).supported = true ∧
    openBranch (contentsRule { base with contentInWriting := .unknown }) = true := by
  decide

private def exampleCase (id description : String) (facts : Facts) : PackageCase :=
  { id, description, findings := (branches facts).map (Branch.map Outcome.text), asOf := some facts.asOf }

def package : Package := {
  id := "personal-concepts"
  title := "Sondervorschriften für Jugendliche und Heranwachsende und Personen- und Sachbegriffe (§§ 10, 11 StGB)"
  cases := [
    exampleCase "pc-youth-jgg-otherwise"
      "Die Tat wurde von einer 16-jährigen Person begangen; das Jugendgerichtsgesetz bestimmt etwas anderes."
      { base with ageYears := some 16, juvenileLawOtherwiseDetermined := .yes },
    exampleCase "pc-young-adult-stgb-applies"
      "Die Tat wurde von einer 20-jährigen Person begangen; eine abweichende Bestimmung im Jugendgerichtsgesetz ist nicht festgestellt."
      { base with ageYears := some 20, juvenileLawOtherwiseDetermined := .no },
    exampleCase "pc-adult-at-twentyone"
      "Die Person war zur Tatzeit 21 Jahre alt; das Jugendgerichtsgesetz bestimmt nach der Feststellung etwas anderes."
      { base with ageYears := some 21, juvenileLawOtherwiseDetermined := .yes },
    exampleCase "pc-under-fourteen"
      "Die Person war zur Tatzeit 13 Jahre alt; das Jugendgerichtsgesetz bestimmt nach der Feststellung etwas anderes."
      { base with ageYears := some 13, juvenileLawOtherwiseDetermined := .yes },
    exampleCase "pc-age-undetermined"
      "Das Alter zur Tatzeit und eine abweichende Bestimmung im Jugendgerichtsgesetz sind nicht festgestellt."
      { base with ageYears := none, juvenileLawOtherwiseDetermined := .unknown },
    exampleCase "pc-relative-direct-line"
      "Die Person ist Verwandte oder Verschwägerte gerader Linie."
      { base with relativeDirectLine := .yes },
    exampleCase "pc-relative-spouse-or-partner"
      "Die Person ist Ehegatte oder Lebenspartner."
      { base with spouseOrPartner := .yes },
    exampleCase "pc-relative-former-spouse-persists"
      "Die Ehe, welche die Beziehung begründet hat, besteht nicht mehr; die Person war Ehegatte."
      { base with spouseOrPartner := .yes, marriagePartnershipEnded := .yes },
    exampleCase "pc-relative-fiance"
      "Die Person ist Verlobte."
      { base with fiance := .yes },
    exampleCase "pc-relative-sibling"
      "Die Person ist Geschwister."
      { base with sibling := .yes },
    exampleCase "pc-relative-siblings-spouse-or-partner"
      "Die Person ist Ehegatte oder Lebenspartner der Geschwister."
      { base with siblingSpouseOrPartner := .yes },
    exampleCase "pc-relative-spouse-partners-sibling"
      "Die Person ist Geschwister der Ehegatten oder Lebenspartner."
      { base with spousePartnerSibling := .yes },
    exampleCase "pc-relative-membership-open"
      "Ob die Person Ehegatte oder Lebenspartner ist, ist nicht festgestellt."
      { base with spouseOrPartner := .unknown },
    exampleCase "pc-foster-parent"
      "Die Person ist Pflegeelternteil."
      { base with fosterParent := .yes },
    exampleCase "pc-foster-child"
      "Die Person ist Pflegekind."
      { base with fosterChild := .yes },
    exampleCase "pc-official-civil-servant-or-judge"
      "Die Person ist nach deutschem Recht Beamter oder Richter."
      { base with civilServantOrJudge := .yes },
    exampleCase "pc-official-other-public-law-relation"
      "Die Person steht in einem sonstigen öffentlich-rechtlichen Amtsverhältnis."
      { base with otherPublicLawServiceRelation := .yes },
    exampleCase "pc-official-appointed-for-admin"
      "Die Person ist sonst dazu bestellt, Aufgaben der öffentlichen Verwaltung wahrzunehmen."
      { base with appointedForPublicAdmin := .yes },
    exampleCase "pc-european-official-member"
      "Die Person ist Mitglied einer aufgeführten Institution der Europäischen Union."
      { base with euInstitutionMember := .yes },
    exampleCase "pc-european-official-employee"
      "Die Person ist Beamter oder sonstiger Bediensteter der Europäischen Union oder einer EU-Einrichtung."
      { base with euOfficialOrEmployee := .yes },
    exampleCase "pc-european-official-commissioned"
      "Die Person ist mit der Wahrnehmung von Aufgaben der Europäischen Union beauftragt."
      { base with euTasksCommissioned := .yes },
    exampleCase "pc-judge-professional"
      "Die Person ist Berufsrichter nach deutschem Recht."
      { base with professionalJudge := .yes },
    exampleCase "pc-specially-obligated-at-authority"
      "Die Person ist ohne Amtsträger zu sein bei einer Behörde beschäftigt und förmlich verpflichtet."
      { base with notOfficial := .yes, employedAtAuthorityOrPublicBody := .yes, formallyObligatedByLaw := .yes },
    exampleCase "pc-specially-obligated-via-body"
      "Die Person ist ohne Amtsträger zu sein über einen Betrieb für eine Behörde tätig und förmlich verpflichtet."
      { base with notOfficial := .yes, employedViaBodyForAuthority := .yes, formallyObligatedByLaw := .yes },
    exampleCase "pc-specially-obligated-is-official"
      "Die Person ist Amtsträger; Tätigkeit bei einer Behörde und förmliche Verpflichtung sind festgestellt."
      { base with notOfficial := .no, employedAtAuthorityOrPublicBody := .yes, employedViaBodyForAuthority := .yes, formallyObligatedByLaw := .yes },
    exampleCase "pc-specially-obligated-open"
      "Ob die Person ohne Amtsträger zu sein tätig ist, ist nicht festgestellt; Tätigkeit über einen Betrieb und förmliche Verpflichtung sind festgestellt."
      { base with notOfficial := .unknown, employedViaBodyForAuthority := .yes, formallyObligatedByLaw := .yes },
    exampleCase "pc-act-attempt-and-remuneration"
      "Die Tat verwirklicht den Tatbestand eines Strafgesetzes, liegt im Versuch und die Gegenleistung besteht in einem Vermögensvorteil."
      { base with realizesCriminalStatuteElements := .yes, attempt := .yes, considerationInAssetAdvantage := .yes },
    exampleCase "pc-court-and-measure"
      "Die Stelle ist ein Gericht und es geht um die Einziehung."
      { base with isCourt := .yes, isForfeiture := .yes },
    exampleCase "pc-intent-special-consequence"
      "Der Tatbestand setzt für die Handlung Vorsatz voraus, lässt für die durch die Tat verursachte besondere Folge jedoch Fahrlässigkeit ausreichen."
      { base with realizesCriminalStatuteElements := .yes, actIntentRequired := .yes, specialConsequenceCausedByAct := .yes, negligenceSufficientForSpecialConsequence := .yes },
    exampleCase "pc-content-transmitted"
      "Der Inhalt wird unabhängig von einer Speicherung mittels Informations- oder Kommunikationstechnik übertragen."
      { base with contentTransmittedWithoutStorageViaICT := .yes }] }

end GermanLegalLean.StGB.PersonalConcepts
