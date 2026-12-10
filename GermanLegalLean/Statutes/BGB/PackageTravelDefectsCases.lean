import GermanLegalLean.Statutes.BGB.PackageTravelDefects
import GermanLegalLean.Statutes.BGB.PackageTravelUnilateralChangesCases

namespace GermanLegalLean.BGB.PackageTravelDefectsCases

open PackageTravelContracts (caseFor finding)
open PackageTravelContractCases (tick event rider hotel carrier openIssue)
open PackageTravelUnilateralChangesCases (day expedition booking)
open PackageTravelDefects

def hotelPlan : ServiceScope := ⟨rider.id,hotel.id,"Vertraglich zugesicherter stufenfreier Zugang",.yes⟩
def transportPlan : ServiceScope := ⟨rider.id,carrier.id,"Geschuldeter Transfer mit Aufnahme des Reisenden",.yes⟩
def hotelDue := 35 * day
def deliveredOnTime : PerformanceHistory :=
  .provided (event "Unterkunft verschafft" hotelDue) (.found (tick hotelDue)) .no
def promised : CharacteristicStandard := .agreed "Stufenfreier Zugang zum vertraglich bezeichneten Raum" .yes .yes
def confirmed : Assessment := ⟨hotelPlan,promised,deliveredOnTime⟩
def inaccessible : Assessment :=
  {confirmed with standard := .agreed "Stufenfreier Zugang zum vertraglich bezeichneten Raum" .yes .no}
def unprovidedAndNotYetDue : Assessment :=
  {inaccessible with performance := .notYetDue (.found (tick (50 * day)))}
def purpose : CharacteristicStandard :=
  .contractualPurpose "Im Vertrag vorausgesetzter Zugang zum Hotel mit Sondergepäck" .yes .yes .no
def ordinary : CharacteristicStandard := .ordinaryUse .yes .yes .yes .yes .yes
def delayed : Assessment := ⟨transportPlan,.agreed "Beförderung im vereinbarten Reisebus" .yes .yes,
  .provided (event "Busbeförderung Stunden später verschafft" (hotelDue + 21600)) (.found (tick hotelDue)) .yes⟩
def absentTransport : Assessment := {delayed with
  standard := .unknown
  performance := .omitted (.found (tick hotelDue)) .yes}
def timelyTransport : Assessment := {delayed with
  performance := .provided (event "Pünktlich abgefahrener Bus" hotelDue) (.found (tick hotelDue)) .no}
def slightDelay : Assessment := {delayed with
  performance := .provided (event "Angemessen gering verspätet" (hotelDue + 60)) (.found (tick hotelDue)) .no}
def allCovered : DefectFile := ⟨rider.id,[confirmed,timelyTransport],.yes⟩
def referrals : List Remedy := [.cure,.selfRemedyAndExpense,.replacements,.accommodation,.termination,.reduction,.damages,.wastedExpenses]

set_option maxRecDepth 4096
set_option maxHeartbeats 25000000

theorem quality_follows_the_actual_contract_and_two_distinct_fallback_levels :
    (supplyWithoutDefectsOwed booking expedition).established ∧
    (confirmed.freeForExaminedAspect booking expedition).established ∧
    (inaccessible.isDefective booking expedition).established ∧
    (unprovidedAndNotYetDue.isDefective booking expedition).established false ∧
    ({confirmed with standard := purpose}.isDefective booking expedition).established ∧
    ({confirmed with standard := .contractualPurpose "Gewünschter Nutzen fehlt" .no .yes .no}.isDefective
      booking expedition).established false ∧
    ({confirmed with standard := ordinary}.freeForExaminedAspect booking expedition).established ∧
    ({confirmed with standard := .ordinaryUse .yes .yes .yes .no .yes}.isDefective booking expedition).established ∧
    ({confirmed with standard := .ordinaryUse .yes .yes .yes .yes .no}.isDefective booking expedition).established ∧
    openIssue ({confirmed with standard := .ordinaryUse .yes .unknown .yes .no .yes}.isDefective booking expedition) :=
  by decide

theorem omitted_and_unreasonably_delayed_services_are_independent_of_agreed_quality :
    (absentTransport.isDefective booking expedition).established ∧
    (delayed.isDefective booking expedition).established ∧
    (timelyTransport.isDefective booking expedition).established false ∧
    (slightDelay.isDefective booking expedition).established false ∧
    openIssue (delayed.isDefective booking {expedition with asOf := tick (hotelDue + 100)}) ∧
    (absentTransport.isDefective booking {expedition with asOf := tick (hotelDue - 1)}).established false ∧
    ({confirmed with performance := .notYetDue (.found (tick (50 * day)))}.freeForExaminedAspect
      booking expedition).established false := by decide

theorem a_completely_evaluated_file_uses_covered_issues_without_equating_unknown_with_conformity :
    (allCovered.provesDefectFree booking expedition).established ∧
    (allCovered.containsDefect booking expedition).established false ∧
    ({allCovered with examined := [inaccessible,timelyTransport]}.containsDefect booking expedition).established ∧
    openIssue ({allCovered with examined := [confirmed]}.provesDefectFree booking expedition) ∧
    openIssue ({allCovered with examined := [confirmed]}.containsDefect booking expedition) ∧
    ({allCovered with examined := [inaccessible]}.containsDefect booking expedition).established ∧
    openIssue ({allCovered with includesAllMaterialPerformanceQuestions := .unknown}.provesDefectFree booking expedition) ∧
    openIssue ({allCovered with examined := [confirmed,inaccessible]}.containsDefect booking expedition) ∧
    (inaccessible.isDefective booking expedition).established ∧
    ({inaccessible with scope.service := "Fremdes Hotel in anderem Vertrag"}.isDefective booking expedition).established false := by decide

theorem each_statutory_remedy_referral_identifies_the_defect_as_one_requirement :
    (referrals.all (fun r => (r.referredFor inaccessible booking expedition).established)) = true ∧
    (referrals.all (fun r => (r.referredFor confirmed booking expedition).established false)) = true := by decide

private def criterionCase (id description : String) (a : Assessment) : PackageCase :=
  caseFor expedition id description [
    finding expedition "organiser-owes-defect-free-package" [supplySource]
      "Reiseveranstalter schuldet die mangelfreie Pauschalreise." (supplyWithoutDefectsOwed booking expedition),
    finding expedition "covered-service-matches-applicable-standard-for-examined-issue" [agreedSource,purposeSource,ordinarySource]
      "Für diesen Vertragsaspekt erfüllt die erbrachte Leistung den einschlägigen Maßstab und leidet an keinem nachgewiesenen Leistungsausfall."
      (a.freeForExaminedAspect booking expedition),
    finding expedition "defect-from-applicable-standard-or-performance" [agreedSource,purposeSource,ordinarySource,performanceSource]
      "Die konkrete Reiseleistung ist wegen eines Beschaffenheitsmangels, Nichtleistung oder unangemessener Verspätung mangelhaft."
      (a.isDefective booking expedition)]

private def remedyCase (id description : String) (a : Assessment) : PackageCase :=
  caseFor expedition id description (referrals.map fun r => finding expedition (reprStr r) [remediesSource,r.source]
    "Der geprüfte Reisemangel erfüllt eine Voraussetzung dieses §-651i-Verweises. Die weiteren Voraussetzungen richten sich nach der benannten Norm."
    (r.referredFor a booking expedition))

private def wholeCase (id description : String) (f : DefectFile) : PackageCase :=
  caseFor expedition id description [
    finding expedition "examined-file-covers-the-contracted-services" [supplySource]
      "Für jede feststehende Reiseleistung liegt ein konkret zugeordneter Mangelbefund vor."
      (f.coversKnownServices booking expedition),
    finding expedition "all-supplied-travel-services-were-conforming" [supplySource]
      "Die geprüfte Gesamtheit der verschafften Leistungen ist nach der vollständigen Akte mangelfrei."
      (f.provesDefectFree booking expedition),
    finding expedition "whole-travel-file-has-a-known-defect" [supplySource]
      "Für die Pauschalreise liegt mindestens ein konkret belegter Reisemangel vor."
      (f.containsDefect booking expedition)]

def cases : List PackageCase := [
  criterionCase "651i-VEREINBARTE-BESCHAFFENHEIT-ERFUELLT" "Der geschuldete stufenfreie Zugang ist tatsächlich rechtzeitig bereitgestellt." confirmed,
  criterionCase "651i-VEREINBARTE-BESCHAFFENHEIT-FEHLT" "Die vertraglich verbindlich zugesicherte Unterkunft ist für dieses Merkmal unzureichend." inaccessible,
  criterionCase "651i-BESCHAFFENHEITSANGABE-VOR-FAELLIGKEIT" "Das Merkmal wird behauptet. Die geschuldete Leistung ist noch nicht verschafft und erst später fällig."
    unprovidedAndNotYetDue,
  criterionCase "651i-VERTRAGLICH-VORAUSGESETZTER-NUTZEN" "Mangels Beschaffenheitsabrede erweist sich die Leistung für den bestätigten vertraglichen Zweck als ungeeignet."
    {confirmed with standard := purpose},
  criterionCase "651i-UEBLICHE-ERWARTBARE-NUTZUNG" "Die tatsächlich verschaffte Leistung ist üblich, für gewöhnliche Zwecke geeignet und erfüllt die begründete Erwartung."
    {confirmed with standard := ordinary},
  criterionCase "651i-UEBLICHKEIT-FEHLT" "Trotz Eignung für einen gewöhnlichen Nutzen fehlt eine bei solchen Pauschalreisen übliche Eigenschaft."
    {confirmed with standard := .ordinaryUse .yes .yes .yes .no .yes},
  criterionCase "651i-VERTRAGLICHER-NUTZEN-OFFEN" "Ob ein konkreter Zweck schon vertraglich vorausgesetzt war, bleibt offen."
    {confirmed with standard := .ordinaryUse .yes .unknown .yes .no .yes},
  criterionCase "651i-GESCHULDETE-LEISTUNG-FEHLT" "Der konkret geschuldete Reisebus ist bis zum maßgeblichen Zeitpunkt nicht verschafft." absentTransport,
  criterionCase "651i-UNANGEMESSENE-VERSPAETUNG" "Die erbrachte Busbeförderung verspätet sich nach rechtlicher Würdigung unangemessen." delayed,
  criterionCase "651i-FREMDER-LEISTUNGSBEFUND" "Die Beanstandung bezieht sich auf kein Hotel des geprüften Pauschalreisevertrags."
    {inaccessible with scope.service := "Fremdes Hotel"},
  wholeCase "651i-GESAMTPRUEFUNG-ALLE-LEISTUNGEN" "Unterkunft und Beförderung sind für die vollständige Akte als vertragsgemäß geprüft."
    allCovered,
  wholeCase "651i-VERTRAGSLEISTUNG-FEHLT-IN-PRUEFAKTE" "Die als vollständig bezeichnete Prüfung enthält nur das Hotel, obwohl auch die Beförderung geschuldet ist."
    {allCovered with examined := [confirmed]},
  remedyCase "651i-MANGEL-EROEFFNET-VERWEISUNGEN" "Konkreter Mangel ist für die benannten Folgevorschriften belegt. Sie behalten ihre weiteren Voraussetzungen." inaccessible,
  remedyCase "651i-MANGELBEWEIS-FEHLT" "Die konkrete und vollständig geprüfte Hotelposition bestätigt keinen Reisemangel." confirmed]

def package : Package := ⟨"package-travel-defects","Reisemangel und Rechte nach § 651i BGB",cases⟩

end GermanLegalLean.BGB.PackageTravelDefectsCases
