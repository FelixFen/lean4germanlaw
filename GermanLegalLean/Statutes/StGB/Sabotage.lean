import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.Sabotage

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev significantSource := "stgb.303b.1.1.significant-disruption"
abbrev nr1Source := "stgb.303b.1.1.1.data-alteration"
abbrev nr2Source := "stgb.303b.1.1.2.harmful-input"
abbrev nr3Source := "stgb.303b.1.1.3.hardware-attack"
abbrev foreignSource := "stgb.303b.2.1.foreign-operation"
abbrev attempt303bSource := "stgb.303b.3.1.attempt"
abbrev serious303bSource := "stgb.303b.4.1.serious-case"
abbrev regular303bSource := "stgb.303b.4.2.regular-examples"
abbrev lossSource := "stgb.303b.4.2.1.large-loss"
abbrev gangSource := "stgb.303b.4.2.2.commercial-or-gang"
abbrev supplySource := "stgb.303b.4.2.3.supply-or-security"
abbrev prep303bSource := "stgb.303b.5.1.preparation-as-202c"
abbrev disruptionSource := "stgb.316b.1.1.disruption"
abbrev postTransportSource := "stgb.316b.1.1.1.postal-or-transport"
abbrev utilitySource := "stgb.316b.1.1.2.utility-supply"
abbrev publicOrderSource := "stgb.316b.1.1.3.public-order"
abbrev attempt316bSource := "stgb.316b.2.1.attempt"
abbrev serious316bSource := "stgb.316b.3.1.serious-case"
abbrev regular316bSource := "stgb.316b.3.2.regular-example"
abbrev telecomSource := "stgb.317.1.1.telecom-disruption"
abbrev attempt317Source := "stgb.317.2.1.attempt"
abbrev negligenceSource := "stgb.317.3.1.negligence"

def sabotageRange : Range := { maxMonths := 36, fineMaxRates := some 360 }
def businessRange : Range := { maxMonths := 60, fineMaxRates := some 360 }
def seriousRange : Range := { minMonths := 6, maxMonths := 120 }
def publicOperationRange : Range := { maxMonths := 60, fineMaxRates := some 360 }
def telecomRange : Range := { maxMonths := 60, fineMaxRates := some 360 }
def negligentRange : Range := { maxMonths := 12, fineMaxRates := some 360 }

structure Incident where
  actor : String
  /-- § 303b Abs. 1: Datenverarbeitung von wesentlicher Bedeutung für einen anderen, erheblich gestört. -/
  essential : Evidence := .yes
  disrupted : Evidence := .yes
  dataAlteration : Evidence := .no
  dataInput : Evidence := .no
  harmIntent : Evidence := .no
  hardwareAttacked : Evidence := .no
  /-- Abs. 2: fremder Betrieb, fremdes Unternehmen oder Behörde. -/
  foreignBusiness : Evidence := .no
  foreignEnterprise : Evidence := .no
  authority : Evidence := .no
  completed : Bool := true
  /-- Abs. 4 Satz 2 Nr. 1 bis 3. -/
  largeLoss : Evidence := .no
  commercialOrGang : Evidence := .no
  supplyOrSecurity : Evidence := .no
  regularEffectRebutted : Evidence := .no
  prep202c : Evidence := .no
  /-- § 316b Abs. 1 -/
  postOrTransport : Evidence := .no
  utilitySupply : Evidence := .no
  publicOrder : Evidence := .no
  thingAttacked : Evidence := .no
  powerWithdrawn : Evidence := .no
  operationPrevented : Evidence := .no
  operationDisturbed : Evidence := .no
  vitalSupplyImpaired : Evidence := .no
  /-- § 317 -/
  publicTelecom : Evidence := .no
  endangered : Evidence := .no
  intent : Evidence := .yes
  negligent : Evidence := .no
  deriving Repr

-- § 303b
def Incident.harmfulInput (i : Incident) : Guard := .all [
  .fact "Daten (§ 202a Abs. 2) werden eingegeben oder übermittelt" i.dataInput [nr2Source],
  .fact "In der Absicht, einem anderen Nachteil zuzufügen" i.harmIntent [nr2Source]]

def Incident.acts (i : Incident) : Guard := .any [
  .fact "Eine Tat nach § 303a Abs. 1" i.dataAlteration [nr1Source],
  i.harmfulInput,
  .fact "Datenverarbeitungsanlage oder Datenträger zerstört, beschädigt, unbrauchbar gemacht, beseitigt oder verändert" i.hardwareAttacked [nr3Source]]

def Incident.base (i : Incident) : Guard := .all [
  .fact "Die Datenverarbeitung ist für einen anderen von wesentlicher Bedeutung" i.essential [significantSource],
  .fact "Die Datenverarbeitung wird erheblich gestört" i.disrupted [significantSource],
  .check "Die Tat ist vollendet" i.completed]

def Incident.sabotage (i : Incident) : Guard := .all [i.base, i.acts]
def Incident.viaNr1 (i : Incident) : Guard :=
  .all [i.base, .fact "Eine Tat nach § 303a Abs. 1" i.dataAlteration [nr1Source]]
def Incident.viaNr2 (i : Incident) : Guard := .all [i.base, i.harmfulInput]
def Incident.viaNr3 (i : Incident) : Guard :=
  .all [i.base, .fact "Datenverarbeitungsanlage oder Datenträger zerstört, beschädigt, unbrauchbar gemacht, beseitigt oder verändert" i.hardwareAttacked [nr3Source]]

def Incident.foreignOperation (i : Incident) : Guard := .all [
  i.sabotage,
  .any [.fact "Fremder Betrieb" i.foreignBusiness [foreignSource],
        .fact "Fremdes Unternehmen" i.foreignEnterprise [foreignSource],
        .fact "Behörde" i.authority [foreignSource]]]

def Incident.attempt303b (i : Incident) : Guard := .all [
  .fact "Die Datenverarbeitung ist für einen anderen von wesentlicher Bedeutung" i.essential [attempt303bSource],
  i.acts,
  .check "Der Versuch ist nicht vollendet" !i.completed]

def Incident.largeLossExample (i : Incident) : Guard :=
  .all [i.foreignOperation, .fact "Vermögensverlust großen Ausmaßes" i.largeLoss [lossSource]]
def Incident.gangExample (i : Incident) : Guard :=
  .all [i.foreignOperation, .fact "Gewerbsmäßig oder als Mitglied einer Computersabotage-Bande" i.commercialOrGang [gangSource]]
def Incident.supplyExample (i : Incident) : Guard :=
  .all [i.foreignOperation, .fact "Versorgung der Bevölkerung oder Sicherheit der Bundesrepublik beeinträchtigt" i.supplyOrSecurity [supplySource]]

def Incident.serious303b (i : Incident) : Guard := .all [
  i.foreignOperation,
  .any [.fact "Vermögensverlust großen Ausmaßes" i.largeLoss [regular303bSource],
        .fact "Gewerbsmäßig oder als Mitglied einer Bande" i.commercialOrGang [regular303bSource],
        .fact "Versorgung der Bevölkerung oder Sicherheit beeinträchtigt" i.supplyOrSecurity [regular303bSource]],
  .deny (.fact "Die Regelwirkung ist widerlegt" i.regularEffectRebutted [serious303bSource])]

def Incident.prep303b (i : Incident) : Guard :=
  .fact "Vorbereitung einer Tat nach § 303b Abs. 1 im Sinne des § 202c" i.prep202c [prep303bSource]

-- § 316b
def Incident.publicOperation (i : Incident) : Guard := .any [
  .fact "Unternehmen oder Anlagen der öffentlichen Postversorgung oder des öffentlichen Verkehrs" i.postOrTransport [postTransportSource],
  .fact "Anlage der öffentlichen Versorgung mit Wasser, Licht, Wärme oder Kraft oder lebenswichtiges Unternehmen" i.utilitySupply [utilitySource],
  .fact "Einrichtung oder Anlage der öffentlichen Ordnung oder Sicherheit" i.publicOrder [publicOrderSource]]

def Incident.disruptive (i : Incident) (op : Guard) : Guard := .all [
  op,
  .any [.fact "Der Betrieb wird verhindert" i.operationPrevented [disruptionSource],
        .fact "Der Betrieb wird gestört" i.operationDisturbed [disruptionSource]],
  .any [.fact "Eine dem Betrieb dienende Sache wird zerstört, beschädigt, beseitigt, verändert oder unbrauchbar gemacht" i.thingAttacked [disruptionSource],
        .fact "Die für den Betrieb bestimmte elektrische Kraft wird entzogen" i.powerWithdrawn [disruptionSource]],
  .check "Die Tat ist vollendet" i.completed]

def Incident.publicDisruption (i : Incident) : Guard := i.disruptive i.publicOperation
def Incident.viaTransport (i : Incident) : Guard :=
  i.disruptive (.fact "Unternehmen oder Anlagen der öffentlichen Postversorgung oder des öffentlichen Verkehrs" i.postOrTransport [postTransportSource])
def Incident.viaUtility (i : Incident) : Guard :=
  i.disruptive (.fact "Anlage der öffentlichen Versorgung mit Wasser, Licht, Wärme oder Kraft oder lebenswichtiges Unternehmen" i.utilitySupply [utilitySource])
def Incident.viaOrder (i : Incident) : Guard :=
  i.disruptive (.fact "Einrichtung oder Anlage der öffentlichen Ordnung oder Sicherheit" i.publicOrder [publicOrderSource])

def Incident.attempt316b (i : Incident) : Guard := .all [
  i.publicOperation,
  .any [.fact "Eine dem Betrieb dienende Sache wird angegriffen" i.thingAttacked [attempt316bSource],
        .fact "Die für den Betrieb bestimmte elektrische Kraft wird entzogen" i.powerWithdrawn [attempt316bSource]],
  .check "Der Versuch ist nicht vollendet" !i.completed]

def Incident.serious316b (i : Incident) : Guard := .all [
  i.publicDisruption,
  .fact "Die Versorgung der Bevölkerung mit lebenswichtigen Gütern ist beeinträchtigt" i.vitalSupplyImpaired [regular316bSource],
  .deny (.fact "Die Regelwirkung ist widerlegt" i.regularEffectRebutted [serious316bSource])]

-- § 317
def Incident.telecom (i : Incident) : Guard := .all [
  .fact "Öffentlichen Zwecken dienende Telekommunikationsanlage" i.publicTelecom [telecomSource],
  .any [.fact "Der Betrieb wird verhindert" i.operationPrevented [telecomSource],
        .fact "Der Betrieb wird gefährdet" i.endangered [telecomSource]],
  .any [.fact "Eine dem Betrieb dienende Sache wird zerstört, beschädigt, beseitigt, verändert oder unbrauchbar gemacht" i.thingAttacked [telecomSource],
        .fact "Die für den Betrieb bestimmte elektrische Kraft wird entzogen" i.powerWithdrawn [telecomSource]],
  .check "Die Tat ist vollendet" i.completed]

def Incident.telecomIntentional (i : Incident) : Guard :=
  .all [i.telecom, .fact "Vorsatz" i.intent [telecomSource]]

def Incident.telecomAttempt (i : Incident) : Guard := .all [
  .fact "Öffentlichen Zwecken dienende Telekommunikationsanlage" i.publicTelecom [attempt317Source],
  .any [.fact "Eine dem Betrieb dienende Sache wird angegriffen" i.thingAttacked [attempt317Source],
        .fact "Die für den Betrieb bestimmte elektrische Kraft wird entzogen" i.powerWithdrawn [attempt317Source]],
  .fact "Vorsatz" i.intent [attempt317Source],
  .check "Der Versuch ist nicht vollendet" !i.completed]

def Incident.telecomNegligent (i : Incident) : Guard :=
  .all [i.telecom, .fact "Fahrlässigkeit" i.negligent [negligenceSource]]

def Incident.findings (i : Incident) : List (Branch String) :=
  [⟨"stgb-303b-sabotage", [significantSource], i.actor, s!"Computersabotage: {sabotageRange.text}", i.sabotage, none⟩,
   ⟨"stgb-303b-nr1", [nr1Source], i.actor, "Computersabotage durch eine Tat nach § 303a Abs. 1", i.viaNr1, none⟩,
   ⟨"stgb-303b-nr2", [nr2Source], i.actor, "Computersabotage durch Eingabe oder Übermittlung von Daten in Nachteilszufügungsabsicht", i.viaNr2, none⟩,
   ⟨"stgb-303b-nr3", [nr3Source], i.actor, "Computersabotage durch Angriff auf Datenverarbeitungsanlage oder Datenträger", i.viaNr3, none⟩,
   ⟨"stgb-303b-2-foreign", [foreignSource], i.actor, s!"Computersabotage gegen fremden Betrieb, fremdes Unternehmen oder Behörde: {businessRange.text}", i.foreignOperation, none⟩,
   ⟨"stgb-303b-3-attempt", [attempt303bSource], i.actor, "Der Versuch der Computersabotage ist strafbar", i.attempt303b, none⟩,
   ⟨"stgb-303b-4-serious", [serious303bSource, regular303bSource], i.actor,
     s!"Besonders schwerer Fall der Computersabotage: {seriousRange.text}", i.serious303b, none⟩,
   ⟨"stgb-303b-4-loss", [lossSource], i.actor, "Regelbeispiel: Vermögensverlust großen Ausmaßes", i.largeLossExample, none⟩,
   ⟨"stgb-303b-4-gang", [gangSource], i.actor, "Regelbeispiel: gewerbsmäßig oder als Mitglied einer Bande", i.gangExample, none⟩,
   ⟨"stgb-303b-4-supply", [supplySource], i.actor, "Regelbeispiel: Beeinträchtigung der Versorgung oder der Sicherheit", i.supplyExample, none⟩,
   ⟨"stgb-303b-5-preparation", [prep303bSource], i.actor, "Vorbereitung nach § 202c (Strafrahmen dort geregelt)", i.prep303b, none⟩,
   ⟨"stgb-316b-disruption", [disruptionSource], i.actor, s!"Störung öffentlicher Betriebe: {publicOperationRange.text}", i.publicDisruption, none⟩,
   ⟨"stgb-316b-transport", [postTransportSource], i.actor, "Betrieb der öffentlichen Post oder des öffentlichen Verkehrs", i.viaTransport, none⟩,
   ⟨"stgb-316b-utility", [utilitySource], i.actor, "Betrieb einer Versorgungsanlage oder eines lebenswichtigen Unternehmens", i.viaUtility, none⟩,
   ⟨"stgb-316b-order", [publicOrderSource], i.actor, "Betrieb einer Einrichtung der öffentlichen Ordnung oder Sicherheit", i.viaOrder, none⟩,
   ⟨"stgb-316b-2-attempt", [attempt316bSource], i.actor, "Der Versuch der Störung öffentlicher Betriebe ist strafbar", i.attempt316b, none⟩,
   ⟨"stgb-316b-3-serious", [serious316bSource, regular316bSource], i.actor,
     s!"Besonders schwerer Fall der Störung öffentlicher Betriebe: {seriousRange.text}", i.serious316b, none⟩,
   ⟨"stgb-317-telecom", [telecomSource], i.actor, s!"Störung von Telekommunikationsanlagen: {telecomRange.text}", i.telecomIntentional, none⟩,
   ⟨"stgb-317-2-attempt", [attempt317Source], i.actor, "Der Versuch der Störung von Telekommunikationsanlagen ist strafbar", i.telecomAttempt, none⟩,
   ⟨"stgb-317-3-negligence", [negligenceSource], i.actor, s!"Fahrlässige Störung von Telekommunikationsanlagen: {negligentRange.text}", i.telecomNegligent, none⟩]

namespace Examples

def wiper : Incident := { actor := "Jonas Wehr", dataAlteration := .yes }
def flooder : Incident := { actor := "Mira Falk", dataInput := .yes, harmIntent := .yes }
def smasher : Incident := { actor := "Tom Reuter", hardwareAttacked := .yes }
def firmHit : Incident := { smasher with actor := "Eva Lang", foreignEnterprise := .yes }
def waterSaboteur : Incident :=
  { actor := "Paul Bender", utilitySupply := .yes, thingAttacked := .yes, operationPrevented := .yes }
def thief : Incident :=
  { actor := "Sven Kurz", postOrTransport := .yes, powerWithdrawn := .yes, operationDisturbed := .yes }
def cableCutter : Incident :=
  { actor := "Uwe Haas", publicTelecom := .yes, thingAttacked := .yes, operationPrevented := .yes }

theorem sabotage_needs_essential_processing_significant_disruption_and_an_act :
    wiper.sabotage.established ∧
    ({ wiper with essential := .no } : Incident).sabotage.established false ∧
    ({ wiper with disrupted := .no } : Incident).sabotage.established false ∧
    ({ wiper with dataAlteration := .no } : Incident).sabotage.established false ∧
    ({ wiper with completed := false } : Incident).attempt303b.established ∧
    ({ wiper with prep202c := .yes } : Incident).prep303b.established := by decide

theorem input_counts_only_with_intent_to_harm :
    flooder.viaNr2.established ∧
    ({ flooder with harmIntent := .no } : Incident).viaNr2.established false ∧
    ({ flooder with dataInput := .no } : Incident).viaNr2.established false ∧
    smasher.viaNr3.established ∧ wiper.viaNr1.established := by decide

theorem foreign_operation_and_regular_example_raise_the_range :
    firmHit.foreignOperation.established ∧
    smasher.foreignOperation.established false ∧
    ({ firmHit with largeLoss := .yes } : Incident).serious303b.established ∧
    firmHit.serious303b.established false ∧
    ({ firmHit with largeLoss := .yes, regularEffectRebutted := .yes } : Incident).serious303b.established false ∧
    seriousRange.minMonths = 6 ∧ seriousRange.maxMonths = 120 ∧ businessRange.maxMonths = 60 := by decide

theorem public_operation_needs_a_public_kind_of_enterprise :
    waterSaboteur.publicDisruption.established ∧
    thief.viaTransport.established ∧
    ({ thief with postOrTransport := .no } : Incident).publicDisruption.established false ∧
    ({ waterSaboteur with operationPrevented := .no } : Incident).publicDisruption.established false ∧
    ({ waterSaboteur with completed := false } : Incident).attempt316b.established ∧
    ({ waterSaboteur with vitalSupplyImpaired := .yes } : Incident).serious316b.established ∧
    waterSaboteur.serious316b.established false := by decide

theorem telecom_disruption_is_punishable_even_when_negligent :
    cableCutter.telecomIntentional.established ∧
    ({ cableCutter with intent := .no, negligent := .yes } : Incident).telecomNegligent.established ∧
    ({ cableCutter with intent := .no, negligent := .yes } : Incident).telecomIntentional.established false ∧
    ({ cableCutter with publicTelecom := .no } : Incident).telecomIntentional.established false ∧
    ({ cableCutter with completed := false } : Incident).telecomAttempt.established ∧
    negligentRange.maxMonths = 12 ∧ telecomRange.maxMonths = 60 := by decide

private def demo (id description : String) (i : Incident) : PackageCase :=
  ⟨"stgb-" ++ id, description, i.findings, none, [],
    ["Wesentliche Bedeutung, Erheblichkeit, Fremdheit des Betriebs, Öffentlichkeit des Betriebs, Absicht, Vorsatz und Fahrlässigkeit sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "303b-nr1" "Jonas Wehr löscht rechtswidrig die Auftragsdatenbank, auf die ein Zulieferer angewiesen ist; der Betrieb steht still." wiper,
  demo "303b-nr2-flood" "Mira Falk überflutet den Shop eines Konkurrenten mit Anfragen, um ihm zu schaden." flooder,
  demo "303b-nr2-no-intent" "Mira Falk spielt versehentlich fehlerhafte Daten ein, ohne jemandem schaden zu wollen." { flooder with harmIntent := .no },
  demo "303b-nr3-pc" "Tom Reuter zerschlägt den Rechner seines Nachbarn, der darauf seine Heimarbeit erledigt." smasher,
  demo "303b-not-essential" "Jonas Wehr löscht Spieldaten auf dem Rechner eines Bekannten; die Datenverarbeitung ist für ihn ohne wesentliche Bedeutung." { wiper with essential := .no, disrupted := .no },
  demo "303b-2-company" "Eva Lang zerstört den Server eines fremden Unternehmens." firmHit,
  demo "303b-2-own-business" "Tom Reuter legt die Bestellsoftware seiner eigenen Firma lahm, auf die ein Kunde angewiesen ist; ein fremder Betrieb ist nicht betroffen." smasher,
  demo "303b-3-attempt" "Der Angriff auf den Server eines Unternehmens scheitert an der Firewall." { firmHit with completed := false },
  demo "303b-4-loss" "Eva Lang legt das Rechenzentrum eines fremden Unternehmens lahm; der Vermögensverlust ist gewaltig." { firmHit with largeLoss := .yes },
  demo "303b-4-gang" "Eine Bande legt gewerbsmäßig fremde Unternehmen mit Erpressungssoftware lahm." { firmHit with commercialOrGang := .yes },
  demo "303b-4-supply" "Der Angriff auf das Rechenzentrum eines Versorgers lässt die Versorgung der Bevölkerung ausfallen." { firmHit with supplyOrSecurity := .yes, authority := .yes },
  demo "303b-4-plain" "Eva Lang zerstört den Server eines fremden Unternehmens; es entsteht kein Regelbeispiel." firmHit,
  demo "303b-5-preparation" "Jonas Wehr beschafft ein Programm zur Computersabotage." { wiper with dataAlteration := .no, prep202c := .yes },
  demo "316b-water" "Paul Bender zerstört eine Pumpe des Wasserwerks; die Versorgung steht." waterSaboteur,
  demo "316b-transport" "Sven Kurz stiehlt Fahrleitungskupfer der Bahn und stört den Verkehr." thief,
  demo "316b-order" "Der Täter zerstört die Funkanlage einer Feuerwehrleitstelle." { publicOrder := .yes, thingAttacked := .yes, operationPrevented := .yes, actor := "Lars Dietz" },
  demo "316b-not-public" "Sven Kurz stiehlt Kabel am Werksbus einer Fabrik; es ist kein öffentlicher Verkehr betroffen." { thief with postOrTransport := .no },
  demo "316b-2-attempt" "Der Anschlag auf die Pumpe scheitert, bevor der Betrieb gestört wird." { waterSaboteur with operationPrevented := .no, completed := false },
  demo "316b-3-serious" "Pauls Anschlag lässt die Wasserversorgung der Stadt ausfallen." { waterSaboteur with vitalSupplyImpaired := .yes },
  demo "316b-3-plain" "Nur die Verbindung eines Industriebetriebs mit der Bahn ist eine Stunde gestört; die Versorgung ist nicht betroffen." thief,
  demo "317-cable" "Uwe Haas kappt vorsätzlich ein Kabel des Telefonnetzes; der Betrieb fällt aus." cableCutter,
  demo "317-negligent" "Ein Baggerfahrer kappt fahrlässig ein Telefonkabel." { cableCutter with actor := "Ben Roth", intent := .no, negligent := .yes },
  demo "317-private" "Uwe Haas kappt die hauseigene Nebenstellenanlage einer Firma, die nicht öffentlichen Zwecken dient." { cableCutter with publicTelecom := .no },
  demo "317-attempt" "Uwe Haas wird beim Ansetzen der Zange gestört, das Kabel bleibt unversehrt." { cableCutter with operationPrevented := .no, completed := false }
]

end Examples

def package : Package := ⟨"sabotage","Computersabotage, Störung öffentlicher Betriebe und Störung von Telekommunikationsanlagen nach §§ 303b, 316b, 317 StGB",Examples.cases⟩

end GermanLegalLean.StGB.Sabotage
