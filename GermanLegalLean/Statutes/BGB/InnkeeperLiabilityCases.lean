import GermanLegalLean.Statutes.BGB.InnkeeperRemedies

namespace GermanLegalLean.BGB.InnkeeperLiabilityCases

open InnkeeperLiability InnkeeperRemedies
open PerformanceBreach (Occurrence)

def atTime (key : String) (mark : Tick) : Occurrence := ⟨key,mark,.yes⟩
def booking : StayRef := ⟨"Buchung G5","Gasthaus H3","Gastwirt Eike","Aufgenommener Gast Nila"⟩
def stay : Stay := ⟨booking,atTime "Aufnahme als Gast" 100,.found none,340,.yes,.yes,.yes⟩
def bag : Property := ⟨⟨booking,"Koffer K-81"⟩,.ordinary,.yes⟩
def money := {bag with kind := .money}
def staff : UndertakingActor := .staff "Zuständige Person am Empfang" booking.innkeeper .yes (.apparent .yes)
def keeper : UndertakingActor := .innkeeper booking.innkeeper
def inside : Bringing := ⟨bag.ref,atTime "Sache zur Beherbergung in das Haus gebracht" 120,.withinInn .yes,.unknown,.unknown,.yes⟩
def directed : Designation := ⟨booking,"Abstellfläche außerhalb",atTime "Konkrete Anweisung an den Gast" 118,staff,.yes,.unknown,.found none⟩
def outside := {inside with route := .designatedOutside directed.outdoorsPlace directed}
def generalPlace :=
  let general := {directed with instructedBy := keeper,generalDeterminationByInnkeeper := .found (some .yes)}
  {outside with route := .designatedOutside directed.outdoorsPlace general}
def staffClaimsGeneral :=
  let misattributed := {directed with generalDeterminationByInnkeeper := .found (some .no)}
  {outside with route := .designatedOutside directed.outdoorsPlace misattributed}
def afterCheckout := {stay with left := .found (some (atTime "Tatsächliches Ende des Aufenthalts" 150))}
def pastCustody := {inside with
  occurred := atTime "Die Kiste wird nach dem Auszug in Obhut genommen" 157
  route := .takenAroundAdmission staff .yes (.after .yes .unknown)}
def storedOutside := {inside with route := .takenOutside staff .yes}

def missing : Damage := ⟨bag.ref,"Schaden durch den bestimmten Kofferverlust",booking.guest,atTime "Konkreter Verlust" 170,
  .loss,.found 1000000,.yes,.unknown,.persists .yes⟩
def wrongRelease := {missing with protection := .alreadyReturned bag.ref (atTime "Andere frühere Rückgabe vor erneutem Einbringen" 119) .yes .unknown .unknown}
def returnedBefore := {missing with protection := .alreadyReturned bag.ref (atTime "Tatsächliche Rückgabe vor Diebstahl zuhause" 155) .yes .unknown .unknown}
def excusedNone : ExcludedCauses := ⟨bag.ref,missing.lossId,.no,.no,.no,.no,.no⟩
def outOfVehicle : VehicleReview := .notLeft .yes
def leftInCar : VehicleReview := .placement ⟨bag.ref,missing.lossId,"Kraftfahrzeug V4",missing.occurred,.yes⟩
def damageClaim (p : Property) (loss : Damage) (s : Stay) (b : Bringing) : Guard := loss.entitlement p s b excusedNone outOfVehicle

def rate : DailyPrice := ⟨booking,atTime "Rechtlich aktuell maßgeblicher Tagespreis des Geschäfts" 160,.found 1200,.yes⟩
def minRate := {rate with actualDailyPriceCents := .found 200}
def upperRate := {rate with actualDailyPriceCents := .found 5200}
def base : SpecialGrounds := ⟨.found none,.found none,.found none⟩
def goodFault : InnkeeperFault := ⟨bag.ref,missing.lossId,booking.innkeeper,.yes,.yes⟩
def faultOnly := {base with attributableFault := .found (some goodFault)}
def collected : SafeReceipt := ⟨bag.ref,atTime "Koffer wird vom Betrieb besonders zur Verwahrung angenommen" 136,keeper,.yes,.unknown,.unknown⟩
def acceptanceOnly := {base with actuallyTakenForSafekeeping := .found (some collected)}
def offered : OfferForSafekeeping := ⟨bag.ref,atTime "Geld wird konkret zur besonderen Verwahrung angeboten" 135,booking.guest,.no,.no,.no,.yes,.yes⟩
def refusal : Refusal := ⟨offered,atTime "Gastwirt lehnt das konkrete Aufbewahrungsangebot ab" 142,keeper,.noRequirement .yes,.yes,.unknown,.unknown⟩
def rejectionOnly := {base with refusals := .found (some refusal)}
def packagingClause := {refusal with container := .required (atTime "Gastwirt verlangt vorab ein verschlossenes Behältnis" 127) .yes .no .unknown}

def knowledge : Knowledge := ⟨bag.ref,missing.lossId,booking.guest,atTime "Gast erlangt tatsächliche Kenntnis vom Kofferverlust" 177,.yes,.unknown⟩
def report : Report := ⟨bag.ref,missing.lossId,booking.guest,booking.innkeeper,atTime "Schadensanzeige geht genau diesem Gastwirt zu" 201,.yes,.yes,.yes,.unknown⟩
def reportedTooLate := {report with promptlyAfterActualKnowledge := .no}
def noNotice : NoticeReview := .noneByPromptTime .yes .yes
def aliasReport := {reportedTooLate with reached := atTime inside.occurred.name 224}
def amountIs (expected actual : Nat) : Guard := .check "Genau der konkrete zuzuerkennende Betrag in Euro-Cent" (actual == expected)
def unclassified (g : Guard) : Bool := !(g.established || g.established false)

set_option maxRecDepth 26000
set_option maxHeartbeats 110000000

theorem actual_introduction_depends_on_placement_phase_and_a_real_authorized_actor :
    (inside.introduced bag stay).established ∧
    (outside.introduced bag stay).established ∧
    (generalPlace.introduced bag stay).established ∧
    (staffClaimsGeneral.introduced bag stay).established false ∧
    (storedOutside.introduced bag stay).established ∧
    (pastCustody.introduced bag afterCheckout).established ∧
    (damageClaim bag missing afterCheckout pastCustody).established ∧
    (damageClaim bag returnedBefore stay inside).established false ∧
    unclassified (damageClaim bag wrongRelease stay inside) ∧
    unclassified (damageClaim bag {missing with occurred := atTime directed.timeslot.name 170} stay outside) := by decide +kernel

theorem subject_and_causal_exclusions_have_separate_provable_witnesses :
    (damageClaim bag missing stay inside).established ∧
    ({bag with kind := .vehicle}.excludedFromReplacement stay missing outOfVehicle).established ∧
    ({bag with kind := .livingAnimal}.excludedFromReplacement stay missing outOfVehicle).established ∧
    (bag.excludedFromReplacement stay missing leftInCar).established ∧
    ({excusedNone with guestCaused := .yes}.blocks missing).established ∧
    ({excusedNone with companionOfGuestCaused := .yes}.blocks missing).established ∧
    ({excusedNone with personAdmittedByGuestCaused := .yes}.blocks missing).established ∧
    ({excusedNone with inherentNatureCaused := .yes}.blocks missing).established ∧
    ({excusedNone with forceMajeureCaused := .yes}.blocks missing).established ∧
    (missing.entitlement bag stay inside {excusedNone with inherentNatureCaused := .yes} outOfVehicle).established false := by decide +kernel

theorem a_proved_amount_below_cap_stays_decidable_and_only_real_exceptions_lift_the_cap :
    (statutoryCap bag stay rate (amountIs 120000)).established ∧
    (statutoryCap bag stay minRate (amountIs 60000)).established ∧
    (statutoryCap bag stay upperRate (amountIs 350000)).established ∧
    (statutoryCap money stay upperRate (amountIs 80000)).established ∧
    (amountOwed missing money stay inside excusedNone outOfVehicle base upperRate (amountIs 80000)).established ∧
    (amountOwed missing money stay inside excusedNone outOfVehicle rejectionOnly upperRate (amountIs 1000000)).established ∧
    (amountOwed missing money stay inside excusedNone outOfVehicle acceptanceOnly upperRate (amountIs 1000000)).established ∧
    (amountOwed missing money stay inside excusedNone outOfVehicle faultOnly upperRate (amountIs 1000000)).established ∧
    (amountOwed {missing with cents := .found 62000} bag stay inside excusedNone outOfVehicle
      {base with attributableFault := .unknown} rate (amountIs 50000)).established false := by decide +kernel

theorem safekeeping_can_be_required_without_turning_a_valid_packaging_condition_into_wrongful_refusal :
    (offered.acceptanceOwed money stay).established ∧
    (offered.mayRequireSealedContainer money stay).established ∧
    ({offered with dangerouslyValuable := .yes}.excepted money stay).established ∧
    ({offered with overlargeGivenRankAndSize := .yes}.acceptanceOwed money stay).established false ∧
    ({offered with excessiveValueGivenRankAndSize := .yes}.acceptanceOwed money stay).established false ∧
    (refusal.unlawfullyRefused money stay inside missing).established ∧
    (packagingClause.unlawfullyRefused money stay inside missing).established false := by decide +kernel

theorem mere_refusal_does_not_exempt_notice_but_actual_custody_and_actor_fault_do :
    (claimForfeited missing money stay inside excusedNone outOfVehicle rejectionOnly knowledge noNotice).established ∧
    (amountOwed missing money stay inside excusedNone outOfVehicle rejectionOnly upperRate (amountIs 1000000)).established ∧
    (recoverableAmount missing money stay inside excusedNone outOfVehicle rejectionOnly upperRate knowledge noNotice
      (amountIs 1000000)).established false ∧
    (recoverableAmount missing money stay inside excusedNone outOfVehicle acceptanceOnly upperRate knowledge noNotice
      (amountIs 1000000)).established ∧
    (claimForfeited missing money stay inside excusedNone outOfVehicle acceptanceOnly knowledge noNotice).established false ∧
    (claimForfeited missing money stay inside excusedNone outOfVehicle faultOnly knowledge noNotice).established false ∧
    (claimForfeited missing money stay inside excusedNone outOfVehicle base knowledge (.reported report .yes)).established false ∧
    unclassified (claimForfeited missing money stay inside excusedNone outOfVehicle base knowledge (.reported reportedTooLate .no)) ∧
    unclassified (claimForfeited missing money stay inside excusedNone outOfVehicle base knowledge (.reported aliasReport .yes)) := by decide +kernel

private def result (id label : String) (sources : List String) (g : Guard) : Branch String := ⟨id,sources,booking.booking,label,g,none⟩
private def demo (id desc : String) (findings : List (Branch String)) : PackageCase := ⟨id,desc,findings,some stay.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "701-ERFASSTE-EINBRINGUNG-UND-AUSNAHMEN" "Ein gewerbsmäßig aufgenommener Gast bringt einen Koffer ein. Wege der Einbringung, tatsächliche spätere Rückgabe und einzelne Haftungsausnahmen werden variiert." [
    result "tragende-grundregel" "Der genau bezeichnete Verlust im erfassten Bereich trägt den Ersatzanspruch des konkret aufgenommenen Gastes" [liabilitySource]
      (damageClaim bag missing stay inside),
    result "im-haus" "Sache wurde während der Aufnahme im Betrieb eingebracht" [insideSource] (inside.introduced bag stay),
    result "bestimmter-ort" "Sache wurde an den vom wirklichen Gastwirt allgemein bestimmten Ort gebracht" [designatedSource]
      (generalPlace.introduced bag stay),
    result "ausserhalb-in-obhut" "Die zur konkreten Tätigkeit als zuständig anzusehende Person nahm die Sache draußen in Obhut" [custodyDuringSource,staffSource]
      (storedOutside.introduced bag stay),
    result "nach-auszug" "Obhut nach dem Auszug ist im rechtlich feststehenden angemessenen Zeitraum erfasst" [custodyAroundSource] (pastCustody.introduced bag afterCheckout),
    result "rückgabe-vorher" "Der tatsächlich spätere Verlust zuhause fällt noch unter diese Einbringung" [liabilitySource] (damageClaim bag returnedBefore stay inside),
    result "begleitperson" "Kausalität der konkret als Begleiter eingeordneten Person trägt die Ausnahme" [guestCauseSource] ({excusedNone with companionOfGuestCaused := .yes}.blocks missing),
    result "beschaffenheit" "Die nachgewiesene stoffliche Beschaffenheit verursacht den konkreten Schaden" [intrinsicCauseSource] ({excusedNone with inherentNatureCaused := .yes}.blocks missing),
    result "höhere-gewalt" "Höhere Gewalt verursacht denselben individuell belegten Verlust" [forceCauseSource] ({excusedNone with forceMajeureCaused := .yes}.blocks missing),
    result "fahrzeug" "Der konkret eingebrachte Gegenstand ist selbst ein Fahrzeug und fällt unter die Ausnahme" [vehicleSource]
      ({bag with kind := .vehicle}.excludedFromReplacement stay missing outOfVehicle),
    result "im-fahrzeug" "Genau dieser Gegenstand wurde im Fahrzeug belassen" [inVehicleSource] (bag.excludedFromReplacement stay missing leftInCar),
    result "tier" "Die Ersatzregel erfasst das konkret bezeichnete lebende Tier nicht" [animalSource]
      ({bag with kind := .livingAnimal}.excludedFromReplacement stay missing outOfVehicle)],
  demo "702-BETRAGSGRENZEN-UND-UNBESCHRÄNKTHEIT" "Am bestimmten Tagespreis bemessene Grenzen. Besondere Obhut, Verschulden und rechtswidrige Ablehnung ändern jeweils eigenständig die Reichweite." [
    result "regelgrenze" "Der rechtlich maßgebliche Tagespreis führt zu einer Regelgrenze von 1.200 Euro" [generalCapSource]
      (statutoryCap bag stay rate (amountIs 120000)),
    result "besondere-grenze" "Für Geld gilt im Fall die besondere Obergrenze von 800 Euro" [valueCapSource]
      (amountOwed missing money stay inside excusedNone outOfVehicle base upperRate (amountIs 80000)),
    result "unbegrenztes-verschulden" "Eigener Verschuldensbefund trägt den tatsächlich festgestellten Schaden ohne gesetzliche Betragsgrenze" [faultSource]
      (amountOwed missing money stay inside excusedNone outOfVehicle faultOnly upperRate (amountIs 1000000)),
    result "unbegrenzte-obhut" "Tatsächlich übernommene Aufbewahrung hebt die gesetzliche Begrenzung auf" [acceptedSource]
      (amountOwed missing money stay inside excusedNone outOfVehicle acceptanceOnly upperRate (amountIs 1000000)),
    result "unbegrenzte-ablehnung" "Rechtswidrig verweigerte Aufbewahrung hebt die gesetzliche Begrenzung auf" [refusalSource]
      (amountOwed missing money stay inside excusedNone outOfVehicle rejectionOnly upperRate (amountIs 1000000))],
  demo "702-AUFNAHMEVONWERTSACHEN" "Ein konkret aufgenommenes Aufbewahrungsangebot bezieht sich auf Geld. Umfang, Gefährlichkeit und gültige Behältnisanforderung werden betrachtet." [
    result "pflicht" "Die angebotene Wertsache ist aufzubewahren" [acceptanceDutySource] (offered.acceptanceOwed money stay),
    result "gefahr" "Eine konkret gefährliche Anlage trifft die gesetzliche Ausnahme zur Aufbewahrungspflicht" [acceptanceExceptionSource]
      ({offered with dangerouslyValuable := .yes}.excepted money stay),
    result "behältnis" "Gastwirt darf ein verschlossenes oder versiegeltes Behältnis für die zu übernehmende Sache verlangen" [packagingSource]
      (offered.mayRequireSealedContainer money stay),
    result "keine-pflichtwidrige-ablehnung" "Ablehnung ohne Erfüllung der wirksamen vorangegangenen Behältnisanforderung war pflichtwidrig" [refusalSource,packagingSource]
      (packagingClause.unlawfullyRefused money stay inside missing)],
  demo "703-SCHADENSANZEIGE-UND-FORDERUNGSERHALT" "Tatsächliche Kenntnis und rechtzeitige Anzeige werden getrennt überprüft. Die fehlende Anzeige verwirkt die konkrete Forderung in der gesetzlichen Grundvariante." [
    result "fehlende-anzeige" "Auch bei pflichtwidrig verweigerter Aufbewahrung kann der Anspruch wegen fehlender unverzüglicher Anzeige erlöschen" [forfeitureSource]
      (claimForfeited missing money stay inside excusedNone outOfVehicle rejectionOnly knowledge noNotice),
    result "betrag-vor-erlöschen" "Dieselbe Akte ergibt vor Prüfung des Erlöschens einen unbeschränkten Schaden von 10.000 Euro" [refusalSource]
      (amountOwed missing money stay inside excusedNone outOfVehicle rejectionOnly upperRate (amountIs 1000000)),
    result "betrag-noch-forderbar" "Der Betrag von 10.000 Euro ist nach Prüfung der fehlenden Anzeige noch durchsetzbar" [forfeitureSource,refusalSource]
      (recoverableAmount missing money stay inside excusedNone outOfVehicle rejectionOnly upperRate knowledge noNotice (amountIs 1000000)),
    result "aufbewahrung-erhält" "Tatsächliche Übernahme der Aufbewahrung blockiert das Erlöschen" [noLapseCustodySource]
      (acceptanceOnly.noLapseDespiteMissingNotice stay inside missing),
    result "verschulden-erhält" "Konkretes Verschulden des Gastwirts blockiert das Erlöschen" [noLapseFaultSource]
      (faultOnly.noLapseDespiteMissingNotice stay inside missing),
    result "zeit-unklar" "Die Anzeigeakte erlaubt trotz widersprüchlicher Zeitmarke die Feststellung des konkret eingetretenen Erlöschens" [forfeitureSource]
      (claimForfeited missing money stay inside excusedNone outOfVehicle base knowledge (.reported aliasReport .yes))]]

def package : Package := ⟨"innkeeper-liability","Haftung des Gastwirts, Wertsachen und Schadensanzeige nach §§ 701–703 BGB",cases⟩

end GermanLegalLean.BGB.InnkeeperLiabilityCases
