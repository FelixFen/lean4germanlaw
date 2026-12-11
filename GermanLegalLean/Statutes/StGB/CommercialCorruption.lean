import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.CommercialCorruption

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev s298Source := "stgb.298.1.1.rigged-bid"
abbrev s298EqualSource := "stgb.298.2.1.negotiated-award-equal"
abbrev s298PreventSource := "stgb.298.3.1.prevented-acceptance"
abbrev s298EffortSource := "stgb.298.3.2.serious-effort"
abbrev s299TakeSource := "stgb.299.1.1.employee-taking"
abbrev s299TakeNr1Source := "stgb.299.1.1.1.unfair-preference"
abbrev s299TakeNr2Source := "stgb.299.1.1.2.breach-of-duty"
abbrev s299GiveSource := "stgb.299.2.1.giving-to-employee"
abbrev s299GiveNr1Source := "stgb.299.2.1.1.unfair-preference"
abbrev s299GiveNr2Source := "stgb.299.2.1.2.breach-of-duty"
abbrev s299aSource := "stgb.299a.1.health-professional-taking"
abbrev s299aNr1Source := "stgb.299a.1.1.prescribing"
abbrev s299aNr2Source := "stgb.299a.1.2.procurement"
abbrev s299aNr3Source := "stgb.299a.1.3.referral"
abbrev s299aMainSource := "stgb.299a.1.unfair-preference-and-penalty"
abbrev s299bSource := "stgb.299b.1.giving-to-health-professional"
abbrev s299bNr1Source := "stgb.299b.1.1.prescribing"
abbrev s299bNr2Source := "stgb.299b.1.2.procurement"
abbrev s299bNr3Source := "stgb.299b.1.3.referral"
abbrev s299bMainSource := "stgb.299b.1.unfair-preference-and-penalty"
abbrev s300Source := "stgb.300.1.severe-case-range"
abbrev s300RuleSource := "stgb.300.2.regular-examples"
abbrev s300R1Source := "stgb.300.2.1.large-benefit"
abbrev s300R2Source := "stgb.300.2.2.commercial-or-gang"
abbrev s301Source := "stgb.301.1.1.complaint-or-public-interest"
abbrev s301AssocSource := "stgb.301.2.1.associations-may-file"
abbrev s304Source := "stgb.304.1.1.damaging-public-objects"
abbrev s304AlterSource := "stgb.304.2.1.altering-appearance"
abbrev s304AttemptSource := "stgb.304.3.1.attempt-punishable"
abbrev s305Source := "stgb.305.1.1.destroying-buildings"
abbrev s305AttemptSource := "stgb.305.2.1.attempt-punishable"
abbrev s305aSource := "stgb.305a.1.1.unlawful-destruction"
abbrev s305aNr1Source := "stgb.305a.1.1.1.plant-equipment"
abbrev s305aNr2Source := "stgb.305a.1.1.2.emergency-equipment"
abbrev s305aNr3Source := "stgb.305a.1.1.3.emergency-vehicle"
abbrev s305aMainSource := "stgb.305a.1.1.destruction-penalty"
abbrev s305aAttemptSource := "stgb.305a.2.1.attempt-punishable"

/-- §§ 299, 299a, 299b, 304: bis drei Jahre oder Geldstrafe. -/
def upToThreeYears : Range := { maxMonths := 36, fineMaxRates := some 360 }
/-- §§ 298, 305, 305a: bis fünf Jahre oder Geldstrafe. -/
def upToFiveYears : Range := { maxMonths := 60, fineMaxRates := some 360 }
/-- § 300 Satz 1: drei Monate bis fünf Jahre. -/
def corruptionSevereRange : Range := { minMonths := 3, maxMonths := 60 }

structure Act where
  actor : String
  intent : Evidence := .yes
  -- § 298
  tender : Evidence := .no
  negotiated : Evidence := .no
  bidGiven : Evidence := .no
  unlawfulAgreement : Evidence := .no
  aimedAtAward : Evidence := .no
  prevented : Evidence := .no
  noEffect : Evidence := .no
  effort : Evidence := .no
  -- §§ 299, 299a, 299b
  business : Evidence := .no
  employee : Evidence := .no
  recipientEmployee : Evidence := .no
  healthProfessional : Evidence := .no
  inCourse : Evidence := .no
  advantage : Evidence := .no
  quid : Evidence := .no
  demanded : Evidence := .no
  letPromised : Evidence := .no
  accepted : Evidence := .no
  offered : Evidence := .no
  promises : Evidence := .no
  grants : Evidence := .no
  purchase : Evidence := .no
  unfair : Evidence := .no
  noConsent : Evidence := .no
  dutyBreach : Evidence := .no
  prescribing : Evidence := .no
  procuring : Evidence := .no
  referral : Evidence := .no
  -- §§ 300, 301
  severe : Evidence := .no
  largeBenefit : Evidence := .no
  commercial : Evidence := .no
  gang : Evidence := .no
  complaint : Evidence := .no
  publicInterest : Evidence := .no
  injured : Evidence := .no
  association : Evidence := .no
  -- §§ 304, 305, 305a
  religious : Evidence := .no
  monument : Evidence := .no
  collection : Evidence := .no
  publicUse : Evidence := .no
  unlawful : Evidence := .no
  unauthorised : Evidence := .no
  damaged : Evidence := .no
  destroyed : Evidence := .no
  altered : Evidence := .no
  notMinor : Evidence := .no
  notTemporary : Evidence := .no
  attempted : Evidence := .no
  foreignThing : Evidence := .no
  building : Evidence := .no
  equipment : Evidence := .no
  valuable : Evidence := .no
  essentialToPlant : Evidence := .no
  essentialToDeployment : Evidence := .no
  emergencyService : Evidence := .no
  motorVehicle : Evidence := .no
  deriving Repr

-- § 298
def Act.rigging (h : Act) (tender : Guard) (src : String) : Guard := .all [
  .fact "Vorsatz" h.intent [src],
  tender,
  .fact "Abgabe eines Angebots" h.bidGiven [src],
  .fact "Rechtswidrige Absprache" h.unlawfulAgreement [src],
  .fact "Absprache zielt darauf, den Veranstalter zur Annahme eines bestimmten Angebots zu veranlassen" h.aimedAtAward [src]]

def Act.tenderBid (h : Act) : Guard :=
  h.rigging (.fact "Ausschreibung über Waren oder Dienstleistungen" h.tender [s298Source]) s298Source
def Act.negotiatedBid (h : Act) : Guard :=
  h.rigging (.fact "Freihändige Vergabe nach vorausgegangenem Teilnahmewettbewerb" h.negotiated [s298EqualSource]) s298EqualSource
def Act.bidRigging (h : Act) : Guard := .any [h.tenderBid, h.negotiatedBid]

def Act.preventedAcceptance (h : Act) : Guard :=
  .fact "Freiwillig verhindert, dass der Veranstalter das Angebot annimmt oder seine Leistung erbringt" h.prevented [s298PreventSource]
def Act.seriousEffort (h : Act) : Guard := .all [
  .fact "Angebot nicht angenommen oder Leistung nicht erbracht, ohne Zutun des Täters" h.noEffect [s298EffortSource],
  .fact "Freiwilliges und ernsthaftes Bemühen, Annahme oder Leistung zu verhindern" h.effort [s298EffortSource]]
def Act.biddingPunishable (h : Act) : Guard := .all [
  h.bidRigging, .neg (.any [h.preventedAcceptance, h.seriousEffort])]

-- § 299
def Act.takes (h : Act) (src : String) : Guard := .any [
  .fact "Fordern" h.demanded [src],
  .fact "Sich versprechen lassen" h.letPromised [src],
  .fact "Annehmen" h.accepted [src]]
def Act.gives (h : Act) (src : String) : Guard := .any [
  .fact "Anbieten" h.offered [src],
  .fact "Versprechen" h.promises [src],
  .fact "Gewähren" h.grants [src]]

def Act.takerIntro (h : Act) : Guard := .all [
  .fact "Vorsatz" h.intent [s299TakeSource],
  .fact "Im geschäftlichen Verkehr" h.business [s299TakeSource],
  .fact "Der Täter ist Angestellter oder Beauftragter eines Unternehmens" h.employee [s299TakeSource]]
def Act.giverIntro (h : Act) : Guard := .all [
  .fact "Vorsatz" h.intent [s299GiveSource],
  .fact "Im geschäftlichen Verkehr" h.business [s299GiveSource],
  .fact "Der Empfänger ist Angestellter oder Beauftragter eines Unternehmens" h.recipientEmployee [s299GiveSource]]

def Act.takeBenefit (h : Act) (src : String) : Guard := .all [
  .fact "Vorteil für sich oder einen Dritten" h.advantage [src],
  .fact "Als Gegenleistung (Unrechtsvereinbarung)" h.quid [src],
  h.takes src]
def Act.giveBenefit (h : Act) (src : String) : Guard := .all [
  .fact "Vorteil für den Empfänger oder einen Dritten" h.advantage [src],
  .fact "Als Gegenleistung (Unrechtsvereinbarung)" h.quid [src],
  h.gives src]

def Act.takingPreference (h : Act) : Guard := .all [
  h.takerIntro, h.takeBenefit s299TakeNr1Source,
  .fact "Bezug von Waren oder Dienstleistungen" h.purchase [s299TakeNr1Source],
  .fact "Unlautere Bevorzugung eines anderen im Wettbewerb" h.unfair [s299TakeNr1Source]]
def Act.takingBreach (h : Act) : Guard := .all [
  h.takerIntro,
  .fact "Ohne Einwilligung des Unternehmens" h.noConsent [s299TakeNr2Source],
  h.takeBenefit s299TakeNr2Source,
  .fact "Bezug von Waren oder Dienstleistungen" h.purchase [s299TakeNr2Source],
  .fact "Verletzung der Pflichten gegenüber dem Unternehmen" h.dutyBreach [s299TakeNr2Source]]
def Act.givingPreference (h : Act) : Guard := .all [
  h.giverIntro, h.giveBenefit s299GiveNr1Source,
  .fact "Bezug von Waren oder Dienstleistungen" h.purchase [s299GiveNr1Source],
  .fact "Unlautere Bevorzugung im Wettbewerb" h.unfair [s299GiveNr1Source]]
def Act.givingBreach (h : Act) : Guard := .all [
  h.giverIntro,
  .fact "Ohne Einwilligung des Unternehmens" h.noConsent [s299GiveNr2Source],
  h.giveBenefit s299GiveNr2Source,
  .fact "Bezug von Waren oder Dienstleistungen" h.purchase [s299GiveNr2Source],
  .fact "Verletzung der Pflichten gegenüber dem Unternehmen" h.dutyBreach [s299GiveNr2Source]]

def Act.employeeTaking (h : Act) : Guard := .any [h.takingPreference, h.takingBreach]
def Act.employeeGiving (h : Act) : Guard := .any [h.givingPreference, h.givingBreach]
def Act.commercialBribery (h : Act) : Guard := .any [h.employeeTaking, h.employeeGiving]

-- §§ 299a, 299b
def Act.healthTakerIntro (h : Act) : Guard := .all [
  .fact "Vorsatz" h.intent [s299aSource],
  .fact "Der Täter ist Angehöriger eines Heilberufs mit staatlich geregelter Ausbildung" h.healthProfessional [s299aSource],
  .fact "Im Zusammenhang mit der Berufsausübung" h.inCourse [s299aSource],
  h.takeBenefit s299aSource]
def Act.healthGiverIntro (h : Act) : Guard := .all [
  .fact "Vorsatz" h.intent [s299bSource],
  .fact "Der Empfänger ist Angehöriger eines Heilberufs im Sinne des § 299a" h.healthProfessional [s299bSource],
  .fact "Im Zusammenhang mit dessen Berufsausübung" h.inCourse [s299bSource],
  h.giveBenefit s299bSource]

def Act.prescribingOf (h : Act) (src : String) : Guard :=
  .fact "Verordnung von Arznei-, Heil- oder Hilfsmitteln oder von Medizinprodukten" h.prescribing [src]
def Act.procuringOf (h : Act) (src : String) : Guard :=
  .fact "Bezug von Arznei- oder Hilfsmitteln oder Medizinprodukten zur unmittelbaren Anwendung" h.procuring [src]
def Act.referralOf (h : Act) (src : String) : Guard :=
  .fact "Zuführung von Patienten oder Untersuchungsmaterial" h.referral [src]

def Act.healthTakingVia (h : Act) (nr : Guard) : Guard := .all [
  h.healthTakerIntro, nr,
  .fact "Unlautere Bevorzugung eines anderen im Wettbewerb" h.unfair [s299aMainSource]]
def Act.healthGivingVia (h : Act) (nr : Guard) : Guard := .all [
  h.healthGiverIntro, nr,
  .fact "Unlautere Bevorzugung im Wettbewerb" h.unfair [s299bMainSource]]

def Act.healthTaking (h : Act) : Guard := .any [
  h.healthTakingVia (h.prescribingOf s299aNr1Source),
  h.healthTakingVia (h.procuringOf s299aNr2Source),
  h.healthTakingVia (h.referralOf s299aNr3Source)]
def Act.healthGiving (h : Act) : Guard := .any [
  h.healthGivingVia (h.prescribingOf s299bNr1Source),
  h.healthGivingVia (h.procuringOf s299bNr2Source),
  h.healthGivingVia (h.referralOf s299bNr3Source)]

-- § 300
def Act.corruption (h : Act) : Guard := .any [h.commercialBribery, h.healthTaking, h.healthGiving]
def Act.corruptionSevere (h : Act) : Guard := .all [
  h.corruption, .fact "Besonders schwerer Fall" h.severe [s300Source]]
def Act.largeBenefitExample (h : Act) : Guard := .all [
  h.corruption, .fact "Vorteil großen Ausmaßes" h.largeBenefit [s300R1Source]]
def Act.commercialOrGangExample (h : Act) : Guard := .all [
  h.corruption, .any [.fact "Gewerbsmäßiges Handeln" h.commercial [s300R2Source],
                      .fact "Mitglied einer Bande zur fortgesetzten Begehung solcher Taten" h.gang [s300R2Source]]]
def Act.corruptionRule (h : Act) : Guard := .any [h.largeBenefitExample, h.commercialOrGangExample]
def Act.range300 (h : Act) : Range :=
  if h.severe == .yes then corruptionSevereRange else upToThreeYears

-- § 301
def Act.commercialProsecutable (h : Act) : Guard := .all [
  h.commercialBribery,
  .any [.fact "Strafantrag gestellt" h.complaint [s301Source],
        .fact "Besonderes öffentliches Interesse, Einschreiten von Amts wegen geboten" h.publicInterest [s301Source]]]
def Act.preferenceCase (h : Act) : Guard := .any [h.takingPreference, h.givingPreference]
def Act.complaintRight (h : Act) : Guard := .all [
  h.commercialBribery,
  .any [.fact "Antragsteller ist der Verletzte" h.injured [s301AssocSource],
        .all [.fact "Antragsteller ist ein Verband oder eine Kammer nach § 8 Abs. 3 Nr. 2 und 4 UWG" h.association [s301AssocSource],
              h.preferenceCase]]]

-- § 304
def Act.protectedObject (h : Act) (src : String) : Guard := .any [
  .fact "Gegenstand der Verehrung oder dem Gottesdienst gewidmete Sache" h.religious [src],
  .fact "Grabmal, öffentliches Denkmal oder Naturdenkmal" h.monument [src],
  .fact "Gegenstand der Kunst, Wissenschaft oder des Gewerbes in öffentlicher Sammlung oder öffentlich aufgestellt" h.collection [src],
  .fact "Gegenstand zum öffentlichen Nutzen oder zur Verschönerung öffentlicher Wege, Plätze oder Anlagen" h.publicUse [src]]

def Act.publicDamage (h : Act) : Guard := .all [
  .fact "Vorsatz" h.intent [s304Source],
  .fact "Rechtswidrig" h.unlawful [s304Source],
  h.protectedObject s304Source,
  .any [.fact "Beschädigen" h.damaged [s304Source], .fact "Zerstören" h.destroyed [s304Source]]]
def Act.publicAlteration (h : Act) : Guard := .all [
  .fact "Vorsatz" h.intent [s304AlterSource],
  .fact "Unbefugt" h.unauthorised [s304AlterSource],
  h.protectedObject s304AlterSource,
  .fact "Erscheinungsbild verändert" h.altered [s304AlterSource],
  .fact "Nicht nur unerheblich" h.notMinor [s304AlterSource],
  .fact "Nicht nur vorübergehend" h.notTemporary [s304AlterSource]]
def Act.publicAttempt (h : Act) : Guard := .all [
  .fact "Vorsatz" h.intent [s304AttemptSource],
  .any [.fact "Rechtswidrig" h.unlawful [s304AttemptSource], .fact "Unbefugt" h.unauthorised [s304AttemptSource]],
  h.protectedObject s304AttemptSource,
  .fact "Unmittelbares Ansetzen" h.attempted [s304AttemptSource]]

-- § 305
def Act.structureOf (h : Act) (src : String) : Guard := .all [
  .fact "Vorsatz" h.intent [src],
  .fact "Rechtswidrig" h.unlawful [src],
  .fact "Fremdes Eigentum" h.foreignThing [src],
  .fact "Gebäude, Schiff, Brücke, Damm, gebaute Straße, Eisenbahn oder anderes Bauwerk" h.building [src]]
def Act.buildingDestruction (h : Act) : Guard := .all [
  h.structureOf s305Source, .fact "Ganz oder teilweise zerstört" h.destroyed [s305Source]]
def Act.buildingAttempt (h : Act) : Guard := .all [
  h.structureOf s305AttemptSource, .fact "Unmittelbares Ansetzen" h.attempted [s305AttemptSource]]

-- § 305a
def Act.equipmentIntro (h : Act) (src : String) : Guard := .all [
  .fact "Vorsatz" h.intent [src], .fact "Rechtswidrig" h.unlawful [src]]
def Act.plantEquipment (h : Act) : Guard := .all [
  .fact "Fremdes technisches Arbeitsmittel von bedeutendem Wert" h.equipment [s305aNr1Source],
  .fact "Fremdes Eigentum" h.foreignThing [s305aNr1Source],
  .fact "Bedeutender Wert" h.valuable [s305aNr1Source],
  .fact "Für Errichtung oder Betrieb einer Anlage nach § 316b Abs. 1 Nr. 1 oder 2 von wesentlicher Bedeutung" h.essentialToPlant [s305aNr1Source]]
def Act.emergencyEquipment (h : Act) : Guard := .all [
  .fact "Technisches Arbeitsmittel" h.equipment [s305aNr2Source],
  .fact "Für den Einsatz wesentlich" h.essentialToDeployment [s305aNr2Source],
  .fact "Von Polizei, Bundeswehr, Feuerwehr, Katastrophenschutz oder Rettungsdienst" h.emergencyService [s305aNr2Source],
  .fact "Bedeutender Wert" h.valuable [s305aNr2Source]]
def Act.emergencyVehicle (h : Act) : Guard := .all [
  .fact "Kraftfahrzeug" h.motorVehicle [s305aNr3Source],
  .fact "Von Polizei, Bundeswehr, Feuerwehr, Katastrophenschutz oder Rettungsdienst" h.emergencyService [s305aNr3Source]]
def Act.equipmentObject (h : Act) : Guard := .any [h.plantEquipment, h.emergencyEquipment, h.emergencyVehicle]
def Act.equipmentVia (h : Act) (nr : Guard) : Guard := .all [
  h.equipmentIntro s305aSource, nr, .fact "Ganz oder teilweise zerstört" h.destroyed [s305aMainSource]]
def Act.equipmentDestruction (h : Act) : Guard := .all [
  h.equipmentIntro s305aSource, h.equipmentObject, .fact "Ganz oder teilweise zerstört" h.destroyed [s305aMainSource]]
def Act.equipmentAttempt (h : Act) : Guard := .all [
  h.equipmentIntro s305aAttemptSource, h.equipmentObject, .fact "Unmittelbares Ansetzen" h.attempted [s305aAttemptSource]]

def Act.findings (h : Act) : List (Branch String) :=
  let b := fun (id src : String) (out : String) (g : Guard) => (⟨id, [src], h.actor, out, g, none⟩ : Branch String)
  [b "stgb-298-1" s298Source s!"Wettbewerbsbeschränkende Absprache bei Ausschreibung: {upToFiveYears.text}" h.tenderBid,
   b "stgb-298-2" s298EqualSource "Freihändige Vergabe nach Teilnahmewettbewerb steht der Ausschreibung gleich" h.negotiatedBid,
   b "stgb-298-3-1" s298PreventSource "Straflos: Annahme des Angebots freiwillig verhindert" (.all [h.bidRigging, h.preventedAcceptance]),
   b "stgb-298-3-2" s298EffortSource "Straflos: freiwilliges und ernsthaftes Bemühen, wenn ohne Zutun keine Annahme" (.all [h.bidRigging, h.seriousEffort]),
   b "stgb-298-punishable" s298Source s!"Absprache strafbar, kein Rücktritt: {upToFiveYears.text}" h.biddingPunishable,
   b "stgb-299-1-1" s299TakeSource "Täter ist Angestellter oder Beauftragter im geschäftlichen Verkehr" h.takerIntro,
   b "stgb-299-1-1-1" s299TakeNr1Source s!"Bestechlichkeit, unlautere Bevorzugung: {upToThreeYears.text}" h.takingPreference,
   b "stgb-299-1-1-2" s299TakeNr2Source s!"Bestechlichkeit, Pflichtverletzung ohne Einwilligung: {upToThreeYears.text}" h.takingBreach,
   b "stgb-299-2-1" s299GiveSource "Empfänger ist Angestellter oder Beauftragter im geschäftlichen Verkehr" h.giverIntro,
   b "stgb-299-2-1-1" s299GiveNr1Source s!"Bestechung, unlautere Bevorzugung: {upToThreeYears.text}" h.givingPreference,
   b "stgb-299-2-1-2" s299GiveNr2Source s!"Bestechung, Pflichtverletzung ohne Einwilligung: {upToThreeYears.text}" h.givingBreach,
   b "stgb-299a-1" s299aSource "Heilberufsangehöriger fordert oder nimmt einen Vorteil als Gegenleistung" h.healthTakerIntro,
   b "stgb-299a-1-1" s299aNr1Source s!"Bestechlichkeit im Gesundheitswesen bei Verordnung: {upToThreeYears.text}" (h.healthTakingVia (h.prescribingOf s299aNr1Source)),
   b "stgb-299a-1-2" s299aNr2Source s!"Bestechlichkeit im Gesundheitswesen beim Bezug: {upToThreeYears.text}" (h.healthTakingVia (h.procuringOf s299aNr2Source)),
   b "stgb-299a-1-3" s299aNr3Source s!"Bestechlichkeit im Gesundheitswesen bei Zuführung: {upToThreeYears.text}" (h.healthTakingVia (h.referralOf s299aNr3Source)),
   b "stgb-299a-main" s299aMainSource s!"Bestechlichkeit im Gesundheitswesen: {upToThreeYears.text}" h.healthTaking,
   b "stgb-299b-1" s299bSource "Vorteil für einen Heilberufsangehörigen als Gegenleistung" h.healthGiverIntro,
   b "stgb-299b-1-1" s299bNr1Source s!"Bestechung im Gesundheitswesen bei Verordnung: {upToThreeYears.text}" (h.healthGivingVia (h.prescribingOf s299bNr1Source)),
   b "stgb-299b-1-2" s299bNr2Source s!"Bestechung im Gesundheitswesen beim Bezug: {upToThreeYears.text}" (h.healthGivingVia (h.procuringOf s299bNr2Source)),
   b "stgb-299b-1-3" s299bNr3Source s!"Bestechung im Gesundheitswesen bei Zuführung: {upToThreeYears.text}" (h.healthGivingVia (h.referralOf s299bNr3Source)),
   b "stgb-299b-main" s299bMainSource s!"Bestechung im Gesundheitswesen: {upToThreeYears.text}" h.healthGiving,
   b "stgb-300-1" s300Source s!"Besonders schwerer Fall der Bestechlichkeit oder Bestechung: {corruptionSevereRange.text}" h.corruptionSevere,
   b "stgb-300-2" s300RuleSource "Regelfall des besonders schweren Falles" h.corruptionRule,
   b "stgb-300-2-1" s300R1Source "Regelbeispiel: Vorteil großen Ausmaßes" h.largeBenefitExample,
   b "stgb-300-2-2" s300R2Source "Regelbeispiel: gewerbsmäßig oder als Bandenmitglied" h.commercialOrGangExample,
   b "stgb-301-1" s301Source "Die Tat nach § 299 ist verfolgbar (Antrag oder besonderes öffentliches Interesse)" h.commercialProsecutable,
   b "stgb-301-2" s301AssocSource "Antragsrecht des Verletzten, in Nr.-1-Fällen auch der Verbände und Kammern" h.complaintRight,
   b "stgb-304-1" s304Source s!"Gemeinschädliche Sachbeschädigung: {upToThreeYears.text}" h.publicDamage,
   b "stgb-304-2" s304AlterSource s!"Verändern des Erscheinungsbildes: {upToThreeYears.text}" h.publicAlteration,
   b "stgb-304-3" s304AttemptSource "Der Versuch der gemeinschädlichen Sachbeschädigung ist strafbar" h.publicAttempt,
   b "stgb-305-1" s305Source s!"Zerstörung von Bauwerken: {upToFiveYears.text}" h.buildingDestruction,
   b "stgb-305-2" s305AttemptSource "Der Versuch der Zerstörung von Bauwerken ist strafbar" h.buildingAttempt,
   b "stgb-305a-1" s305aSource "Rechtswidrig handelnder Täter" (h.equipmentIntro s305aSource),
   b "stgb-305a-1-1" s305aNr1Source s!"Zerstörung eines Arbeitsmittels für Anlagen: {upToFiveYears.text}" (h.equipmentVia h.plantEquipment),
   b "stgb-305a-1-2" s305aNr2Source s!"Zerstörung eines Einsatzmittels: {upToFiveYears.text}" (h.equipmentVia h.emergencyEquipment),
   b "stgb-305a-1-3" s305aNr3Source s!"Zerstörung eines Einsatzfahrzeugs: {upToFiveYears.text}" (h.equipmentVia h.emergencyVehicle),
   b "stgb-305a-main" s305aMainSource s!"Zerstörung wichtiger Arbeitsmittel: {upToFiveYears.text}" h.equipmentDestruction,
   b "stgb-305a-2" s305aAttemptSource "Der Versuch der Zerstörung wichtiger Arbeitsmittel ist strafbar" h.equipmentAttempt]

namespace Examples

def bidder : Act := { actor := "Bauhof Nord GmbH", tender := .yes, bidGiven := .yes, unlawfulAgreement := .yes, aimedAtAward := .yes }
def buyer : Act :=
  { actor := "Ina Voss", business := .yes, employee := .yes, advantage := .yes, quid := .yes, accepted := .yes, purchase := .yes, unfair := .yes }
def supplier : Act :=
  { actor := "Jan Lorenz", business := .yes, recipientEmployee := .yes, advantage := .yes, quid := .yes, grants := .yes, purchase := .yes, unfair := .yes }
def doctor : Act :=
  { actor := "Dr. Eva Brandt", healthProfessional := .yes, inCourse := .yes, advantage := .yes, quid := .yes, demanded := .yes, prescribing := .yes, unfair := .yes }
def representative : Act :=
  { actor := "Ralf Maas", healthProfessional := .yes, inCourse := .yes, advantage := .yes, quid := .yes, offered := .yes, referral := .yes, unfair := .yes }
def vandal : Act := { actor := "Paul Gerd", unlawful := .yes, monument := .yes, damaged := .yes }
def demolisher : Act := { actor := "Kurt Esch", unlawful := .yes, foreignThing := .yes, building := .yes, destroyed := .yes }
def saboteur : Act :=
  { actor := "Lars Obst", unlawful := .yes, equipment := .yes, foreignThing := .yes, valuable := .yes, essentialToPlant := .yes, destroyed := .yes }

theorem bid_rigging_needs_agreement_and_no_withdrawal :
    bidder.tenderBid.established ∧ bidder.biddingPunishable.established ∧
    ({ bidder with tender := .no, negotiated := .yes } : Act).negotiatedBid.established ∧
    ({ bidder with tender := .no } : Act).bidRigging.established false ∧
    ({ bidder with unlawfulAgreement := .no } : Act).bidRigging.established false ∧
    ({ bidder with aimedAtAward := .no } : Act).bidRigging.established false ∧
    ({ bidder with prevented := .yes } : Act).biddingPunishable.established false ∧
    ({ bidder with noEffect := .yes, effort := .yes } : Act).biddingPunishable.established false ∧
    ({ bidder with noEffect := .yes } : Act).biddingPunishable.established := by decide +kernel

theorem commercial_bribery_needs_agreement_and_preference_or_breach :
    buyer.takingPreference.established ∧ supplier.givingPreference.established ∧
    ({ buyer with unfair := .no, noConsent := .yes, dutyBreach := .yes } : Act).takingBreach.established ∧
    ({ supplier with unfair := .no, noConsent := .yes, dutyBreach := .yes } : Act).givingBreach.established ∧
    ({ buyer with quid := .no } : Act).commercialBribery.established false ∧
    ({ buyer with employee := .no } : Act).commercialBribery.established false ∧
    ({ buyer with unfair := .no, noConsent := .no, dutyBreach := .yes } : Act).commercialBribery.established false ∧
    ({ supplier with recipientEmployee := .no } : Act).employeeGiving.established false ∧
    ({ buyer with accepted := .no, demanded := .yes } : Act).takingPreference.established ∧
    ({ buyer with accepted := .no } : Act).takingPreference.established false := by decide +kernel

theorem health_corruption_needs_profession_and_area :
    doctor.healthTaking.established ∧ representative.healthGiving.established ∧
    ({ doctor with prescribing := .no, procuring := .yes } : Act).healthTaking.established ∧
    ({ doctor with healthProfessional := .no } : Act).healthTaking.established false ∧
    ({ doctor with inCourse := .no } : Act).healthTaking.established false ∧
    ({ doctor with prescribing := .no } : Act).healthTaking.established false ∧
    ({ doctor with unfair := .no } : Act).healthTaking.established false ∧
    ({ representative with healthProfessional := .no } : Act).healthGiving.established false ∧
    ({ representative with quid := .no } : Act).healthGiving.established false := by decide +kernel

theorem severe_corruption_needs_offence_and_range :
    ({ buyer with largeBenefit := .yes } : Act).largeBenefitExample.established ∧
    ({ doctor with gang := .yes } : Act).commercialOrGangExample.established ∧
    ({ supplier with commercial := .yes } : Act).corruptionRule.established ∧
    ({ buyer with severe := .yes } : Act).corruptionSevere.established ∧
    ({ buyer with quid := .no, largeBenefit := .yes } : Act).largeBenefitExample.established false ∧
    ({ buyer with quid := .no, severe := .yes } : Act).corruptionSevere.established false ∧
    buyer.corruptionRule.established false ∧
    buyer.range300 = upToThreeYears ∧
    ({ buyer with severe := .yes } : Act).range300 = corruptionSevereRange := by decide +kernel

theorem commercial_bribery_needs_complaint_or_public_interest :
    ({ buyer with complaint := .yes } : Act).commercialProsecutable.established ∧
    ({ buyer with publicInterest := .yes } : Act).commercialProsecutable.established ∧
    buyer.commercialProsecutable.established false ∧
    ({ buyer with complaint := .no, publicInterest := .no } : Act).commercialProsecutable.established false ∧
    ({ buyer with quid := .no, complaint := .yes } : Act).commercialProsecutable.established false ∧
    ({ buyer with injured := .yes } : Act).complaintRight.established ∧
    ({ buyer with association := .yes } : Act).complaintRight.established ∧
    ({ buyer with association := .yes, unfair := .no, noConsent := .yes, dutyBreach := .yes } : Act).complaintRight.established false := by decide +kernel

theorem public_objects_need_protected_object_and_damage :
    vandal.publicDamage.established ∧
    ({ vandal with monument := .no } : Act).publicDamage.established false ∧
    ({ vandal with damaged := .no } : Act).publicDamage.established false ∧
    ({ vandal with unlawful := .no } : Act).publicDamage.established false ∧
    ({ vandal with damaged := .no, altered := .yes, unauthorised := .yes, notMinor := .yes, notTemporary := .yes } : Act).publicAlteration.established ∧
    ({ vandal with damaged := .no, altered := .yes, unauthorised := .yes, notMinor := .yes } : Act).publicAlteration.established false ∧
    ({ vandal with damaged := .no, attempted := .yes } : Act).publicAttempt.established ∧
    ({ vandal with damaged := .no } : Act).publicAttempt.established false := by decide +kernel

theorem destruction_needs_foreign_structure_or_listed_equipment :
    demolisher.buildingDestruction.established ∧
    ({ demolisher with foreignThing := .no } : Act).buildingDestruction.established false ∧
    ({ demolisher with building := .no } : Act).buildingDestruction.established false ∧
    ({ demolisher with destroyed := .no, attempted := .yes } : Act).buildingAttempt.established ∧
    saboteur.equipmentDestruction.established ∧
    ({ saboteur with valuable := .no } : Act).equipmentDestruction.established false ∧
    ({ saboteur with essentialToPlant := .no } : Act).equipmentDestruction.established false ∧
    ({ saboteur with foreignThing := .no } : Act).equipmentDestruction.established false ∧
    ({ saboteur with equipment := .no, essentialToPlant := .no, motorVehicle := .yes, emergencyService := .yes } : Act).equipmentDestruction.established ∧
    ({ saboteur with destroyed := .no, attempted := .yes } : Act).equipmentAttempt.established := by decide +kernel

private def demo (id description : String) (h : Act) : PackageCase :=
  ⟨"stgb-" ++ id, description, h.findings, none, [],
    ["Vorsatz, Rechtswidrigkeit, Absprache, Unrechtsvereinbarung, unlautere Bevorzugung, Heilberuf, Gegenstandsart, Wert, Strafantrag und Rücktritt sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "298-bid" "Mehrere Bauunternehmen sprechen ab, wer bei der Ausschreibung das Angebot zum Zuschlag bringt; eines gibt das abgesprochene Angebot ab." bidder,
  demo "298-negotiated" "Das abgesprochene Angebot wird in einer freihändigen Vergabe nach Teilnahmewettbewerb abgegeben." { bidder with tender := .no, negotiated := .yes },
  demo "298-no-agreement" "Das Unternehmen bietet ohne rechtswidrige Absprache an." { bidder with unlawfulAgreement := .no },
  demo "298-prevented" "Der Bieter verhindert freiwillig, dass der Veranstalter das abgesprochene Angebot annimmt." { bidder with prevented := .yes },
  demo "298-effort" "Der Veranstalter lehnt ohne Zutun des Bieters ab; der Bieter hatte sich freiwillig und ernsthaft bemüht." { bidder with noEffect := .yes, effort := .yes },
  demo "299-taking-preference" "Die Einkäuferin lässt sich eine Reise schenken und bestellt dafür beim Geber statt bei einem Konkurrenten." buyer,
  demo "299-taking-breach" "Der Einkäufer verlangt ohne Wissen der Firma Geld dafür, einen schlechteren Lieferanten zu bestellen." { buyer with unfair := .no, noConsent := .yes, dutyBreach := .yes },
  demo "299-giving-preference" "Der Lieferant schenkt dem Einkäufer ein Gerät, damit dieser ihn bei der Bestellung bevorzugt." supplier,
  demo "299-giving-breach" "Der Lieferant zahlt dem Einkäufer ohne Wissen der Firma Geld für einen pflichtwidrigen Auftrag." { supplier with unfair := .no, noConsent := .yes, dutyBreach := .yes },
  demo "299-no-quid" "Der Einkäufer nimmt ein übliches Werbegeschenk ohne Verknüpfung mit einer Bestellung an." { buyer with quid := .no },
  demo "299-consented" "Die Firma hat in die Zuwendung eingewilligt; es gibt keine Pflichtverletzung." { buyer with unfair := .no, noConsent := .no, dutyBreach := .no },
  demo "299a-prescribing" "Die Ärztin fordert eine Provision dafür, bestimmte Arzneimittel zu verordnen." doctor,
  demo "299a-procurement" "Der Zahnarzt lässt sich für den Bezug bestimmter Implantate beim Hersteller einen Bonus versprechen." { doctor with prescribing := .no, procuring := .yes, demanded := .no, letPromised := .yes },
  demo "299a-referral" "Die Radiologin nimmt Geld dafür, Patienten einer bestimmten Klinik zuzuführen." { doctor with prescribing := .no, referral := .yes, demanded := .no, accepted := .yes },
  demo "299a-no-profession" "Ein Verwaltungsmitarbeiter ohne Heilberuf fordert einen Vorteil für die Empfehlung eines Mittels." { doctor with healthProfessional := .no },
  demo "299b-prescribing" "Der Pharmavertreter zahlt einem Arzt Geld für die Verordnung seines Präparats." { representative with referral := .no, prescribing := .yes },
  demo "299b-procurement" "Der Hersteller verspricht einem Arzt Rabatte für den Bezug seiner Hilfsmittel." { representative with referral := .no, procuring := .yes, offered := .no, promises := .yes },
  demo "299b-referral" "Die Klinik bietet einem niedergelassenen Arzt Geld, wenn er Patienten zuführt." representative,
  demo "299b-no-quid" "Der Vertreter bewirtet den Arzt bei einer reinen Fortbildung ohne Gegenleistung." { representative with quid := .no },
  demo "300-large" "Der Vorteil ist ein Betrag in sechsstelliger Höhe." { buyer with severe := .yes, largeBenefit := .yes },
  demo "300-gang" "Der Täter gehört einer Bande an, die sich zur fortgesetzten Bestechung zusammengeschlossen hat." { supplier with severe := .yes, gang := .yes },
  demo "300-commercial" "Der Arzt lässt sich gewerbsmäßig Provisionen zahlen." { doctor with severe := .yes, commercial := .yes },
  demo "300-no-offence" "Der Vorteil ist groß, aber es fehlt die Gegenleistung." { buyer with severe := .yes, largeBenefit := .yes, quid := .no },
  demo "301-complaint" "Das betroffene Unternehmen stellt Strafantrag." { buyer with complaint := .yes },
  demo "301-public-interest" "Die Staatsanwaltschaft bejaht das besondere öffentliche Interesse." { buyer with publicInterest := .yes },
  demo "301-no-complaint" "Weder Antrag noch besonderes öffentliches Interesse." buyer,
  demo "301-injured" "Das geschädigte Unternehmen ist antragsberechtigt." { buyer with injured := .yes },
  demo "301-association" "Ein Wettbewerbsverband will den Antrag bei einer unlauteren Bevorzugung stellen." { buyer with association := .yes },
  demo "301-association-breach" "Der Verband will den Antrag bei einer bloßen Pflichtverletzung stellen." { buyer with association := .yes, unfair := .no, noConsent := .yes, dutyBreach := .yes },
  demo "304-damage" "Der Täter beschädigt ein öffentliches Denkmal." vandal,
  demo "304-religious" "Der Täter zerstört ein dem Gottesdienst gewidmetes Kreuz." { vandal with monument := .no, religious := .yes, damaged := .no, destroyed := .yes },
  demo "304-alteration" "Der Täter sprüht großflächig und dauerhaft ein Graffiti auf ein Denkmal." { vandal with damaged := .no, altered := .yes, unauthorised := .yes, notMinor := .yes, notTemporary := .yes },
  demo "304-attempt" "Der Täter setzt die Spitzhacke am Denkmal an, wird aber gestört." { vandal with damaged := .no, attempted := .yes },
  demo "304-private" "Der Täter beschädigt eine gewöhnliche Gartenfigur im Privatgarten." { vandal with monument := .no },
  demo "304-temporary" "Die Kreideschrift am Denkmal wäscht der nächste Regen ab." { vandal with damaged := .no, altered := .yes, unauthorised := .yes, notMinor := .yes },
  demo "305-destroy" "Der Täter sprengt eine fremde Brücke." demolisher,
  demo "305-attempt" "Der Täter legt die Sprengladung an die Brücke, die nicht zündet." { demolisher with destroyed := .no, attempted := .yes },
  demo "305-own" "Der Eigentümer reißt sein eigenes Haus ab." { demolisher with foreignThing := .no },
  demo "305a-plant" "Der Täter zerstört den Spezialkran, der für den Bau eines Kraftwerks wesentlich ist." saboteur,
  demo "305a-emergency-equipment" "Der Täter zerstört ein für den Einsatz wesentliches Rettungsgerät der Feuerwehr von bedeutendem Wert." { saboteur with equipment := .yes, essentialToPlant := .no, foreignThing := .no, essentialToDeployment := .yes, emergencyService := .yes },
  demo "305a-vehicle" "Der Täter brennt einen Streifenwagen aus." { saboteur with equipment := .no, essentialToPlant := .no, valuable := .no, motorVehicle := .yes, emergencyService := .yes },
  demo "305a-attempt" "Der Täter wird beim Anlegen der Brandsätze am Kran gestellt." { saboteur with destroyed := .no, attempted := .yes },
  demo "305a-low-value" "Das zerstörte Arbeitsmittel hat keinen bedeutenden Wert." { saboteur with valuable := .no }
]

end Examples

def package : Package := ⟨"commercial-corruption","Absprachen bei Ausschreibungen, Bestechlichkeit und Bestechung, Strafantrag, gemeinschädliche Sachbeschädigung und Zerstörungstaten nach §§ 298 bis 305a StGB",Examples.cases⟩

end GermanLegalLean.StGB.CommercialCorruption
