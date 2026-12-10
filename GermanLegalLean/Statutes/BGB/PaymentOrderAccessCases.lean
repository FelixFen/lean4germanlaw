import GermanLegalLean.Statutes.BGB.PaymentOrderAccess
import GermanLegalLean.Statutes.BGB.PaymentServiceAgreementsCases

namespace GermanLegalLean.BGB.PaymentOrderAccessCases

open PaymentOrderAccess
open PaymentServiceAgreements (Order Transaction)
open PaymentServiceAgreementsCases (date dateEvent asOf scope framework unsettled)
open AvoidanceGrounds (Moment)
open Deadlines (Date)
open Obligations (Datum)

def payer := scope.user
def issuer := scope.serviceProvider
def transfer : Transaction := ⟨"Zahlung E-615",payer,"P-19",.transmits,.yes,.unknown,.yes⟩
def given := dateEvent "Der Zahler erteilt wirklich Auftrag A-615" (date 2026 10 9 46500)
def order : Order := ⟨scope,"Auftrag A-615",transfer.id,payer,issuer,given.event,.direct issuer,.yes,.yes⟩
def caseData : OrderCase := ⟨framework,order,transfer⟩
def evening := dateEvent "Eingang Freitag bei der führenden Bank" (date 2026 10 9 61200)
def receipt : Receipt := ⟨scope,order.id,issuer,evening,.yes,.unknown⟩
def preCutoffReceipt := {receipt with
  actual := dateEvent "Eingang genau an der Schwelle" (date 2026 10 9 57600)}
def saturday := dateEvent "Auftrag geht an nachweislich geschäftsfreiem Samstag ein" (date 2026 10 10 50400)
def offDayReceipt := {receipt with actual := saturday}

def day9 := (date 2026 10 9).day
def day10 := (date 2026 10 10).day
def day11 := (date 2026 10 11).day
def day12 := (date 2026 10 12).day
def day13 := (date 2026 10 13).day
def day14 := (date 2026 10 14).day
def calendar : Calendar := ⟨scope,issuer,transfer.id,
  [⟨day9,.yes⟩,⟨day10,.no⟩,⟨day11,.no⟩,⟨day12,.yes⟩,⟨day13,.yes⟩,⟨day14,.yes⟩],.yes⟩
def cutoff : DailyCutoff := ⟨scope,issuer,day9,57600,.yes⟩
def fixed : Schedule := ⟨scope,order.id,payer,issuer,
  (dateEvent "Termin für die Ausführung ist vereinbart" (date 2026 10 7 36000)).event,
  .atFixedDay (.found day13),.yes,.unknown,.unknown⟩
def dueByPeriod := {fixed with start := .onPeriodEnd (.found day11) .yes}
def withFunds : Schedule := {fixed with
  start := .whenFundsMadeAvailable (dateEvent "Für diesen Auftrag bestimmte Mittel werden bereitgestellt" (date 2026 10 13 36100)) .yes}
private def aliceAsOfMonday : OrderCase := {caseData with context := {framework with
  evaluated := date 2026 10 12 39000
  contract := {framework.contract with asOf := (date 2026 10 12 39000).tick?.getD 0}}}
private def missingCalendar := {calendar with days := [⟨day9,.yes⟩,⟨day10,.no⟩,⟨day12,.yes⟩]}
private def disputedCalendar := {calendar with days := calendar.days ++ [BusinessDayFact.mk day10 .yes]}
private def aliasDeposit := {fixed with
  start := .whenFundsMadeAvailable (dateEvent receipt.actual.event.name (date 2026 10 13 36100)) .yes}
private def aliasArrangement := {fixed with agreement := (dateEvent receipt.actual.event.name (date 2026 10 7 36000)).event}
private def wrongProvider := {fixed with usersOwnProvider := "Nicht zuständiger Anbieter"}
def anchor (r : Receipt) (l : Calendar) (cut : Datum (Option DailyCutoff))
    (scheduled : Datum (Option Schedule)) (expected : Date) : Guard :=
  r.withExecutionAnchor caseData l cut scheduled fun actual =>
    .check ("Rechtlich maßgeblicher Tag ist " ++ Deadlines.dateText expected) (actual == expected)
def ordinaryDay (r : Receipt) (q : OrderCase) (l : Calendar) (day : Date) : Guard :=
  r.withOrdinaryTime q l fun time => .check "Allgemeiner Zugangstag stimmt überein" (time.day == day)

set_option maxRecDepth 18000
set_option maxHeartbeats 88000000

theorem actual_receipt_and_regular_access_are_distinct_from_execution_cutoff :
    (receipt.observed caseData).established ∧
    (ordinaryDay receipt caseData calendar day9).established ∧
    (anchor receipt calendar (.found (some cutoff)) (.found none) day12).established ∧
    (anchor preCutoffReceipt calendar (.found (some cutoff)) (.found none) day9).established ∧
    (ordinaryDay offDayReceipt caseData calendar day12).established ∧
    (offDayReceipt.ordinarilyEffectiveByAssessment caseData calendar).established ∧
    unsettled (offDayReceipt.ordinarilyEffectiveByAssessment aliceAsOfMonday calendar) := by decide +kernel

theorem statutory_business_days_can_include_weekend_and_preserve_gaps_and_conflicts :
    (ordinaryDay offDayReceipt caseData {calendar with days := [⟨day10,.yes⟩]} day10).established ∧
    unsettled (ordinaryDay offDayReceipt caseData missingCalendar day12) ∧
    unsettled (ordinaryDay offDayReceipt caseData disputedCalendar day12) ∧
    (ordinaryDay {receipt with provider := "Unbeteiligte Bank"} caseData calendar day9).established false := by decide +kernel

theorem a_fixed_period_end_or_funds_schedule_is_only_an_execution_fiction :
    (anchor receipt calendar (.found (some cutoff)) (.found (some fixed)) day13).established ∧
    (anchor receipt calendar (.found (some cutoff)) (.found (some dueByPeriod)) day12).established ∧
    (anchor receipt calendar .unknown (.found (some withFunds)) day13).established ∧
    (ordinaryDay receipt caseData calendar day9).established ∧
    (anchor receipt calendar .unknown (.found (some wrongProvider)) day13).established false ∧
    unsettled (anchor receipt calendar .unknown (.found (some aliasDeposit)) day13) ∧
    unsettled (anchor receipt calendar .unknown (.found (some aliasArrangement)) day13) := by decide +kernel

private def finding (id : String) (sources : List String) (outcome : String) (g : Guard) :
    Branch String := ⟨id,sources,order.id,outcome,g,none⟩
private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨id,description,findings,asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "675n-ZUGANG-UND-ANNAHMESCHWELLE" "Ein Auftrag geht Freitag nach der konkret belegten gültigen Annahmeschwelle ein." [
    finding "tatsaechlich" [accessSource] "Der Auftrag ist am Freitag tatsächlich beim zuständigen Zahlungsdienstleister zugegangen"
      (receipt.observed caseData),
    finding "allgemeiner-zugang" [accessSource] "Allgemeiner Zugang bleibt am Geschäftstag Freitag"
      (ordinaryDay receipt caseData calendar day9),
    finding "fristbeginn" [cutoffSource] "Nur für die Ausführungsfrist wird der folgende Geschäftstag Montag maßgeblich"
      (anchor receipt calendar (.found (some cutoff)) (.found none) day12),
    finding "genaue-schwelle" [cutoffSource] "Auftrag genau an der Schwelle wird wie Auftrag nach der Schwelle behandelt"
      (anchor preCutoffReceipt calendar (.found (some cutoff)) (.found none) day12)],
  demo "675n-GESCHAEFTSTAG-UND-KALENDER" "Der Auftrag erreicht Samstag den Anbieter. Die Kalenderakte des konkret maßgeblichen Zahlungsdienstleisters variiert." [
    finding "montag" [offDaySource,calendarSource] "An nachweislich geschäftsfreiem Samstag eingegangener Auftrag gilt Montag als zugegangen"
      (ordinaryDay offDayReceipt caseData calendar day12),
    finding "samstag-mit-betrieb" [calendarSource] "Samstag ist beim eigenen nachweislich zur Ausführung tätigen Anbieter Geschäftstag"
      (ordinaryDay offDayReceipt caseData {calendar with days := [⟨day10,.yes⟩]} day10),
    finding "akt-offen" [offDaySource] "Bei fehlender Einschätzung eines dazwischenliegenden Tags steht die Fiktion sicher fest"
      (ordinaryDay offDayReceipt caseData missingCalendar day12),
    finding "akt-streit" [calendarSource] "Trotz widersprechender Kalenderakte ist derselbe Geschäftstag belegbar"
      (ordinaryDay offDayReceipt caseData disputedCalendar day12)],
  demo "675n-AUSFUEHRUNGSVEREINBARUNG" "Fester Tag, Fristende und Mittelbereitstellung werden auf genau diesen Auftrag und seinen Zahlungskontext bezogen." [
    finding "fester-tag" [scheduledSource] "Der vereinbarte Geschäftstag ist für die Frist als Zugangsbezug maßgeblich"
      (anchor receipt calendar .unknown (.found (some fixed)) day13),
    finding "fristende-sonntag" [scheduledSource,scheduledOffDaySource] "Vereinbartes Fristende am geschäftsfreien Sonntag führt für die Ausführungsfrist auf Montag"
      (anchor receipt calendar .unknown (.found (some dueByPeriod)) day12),
    finding "mittelbereitstellung" [scheduledSource] "Termin der tatsächlich zugeordneten Mittelbereitstellung ist für die Ausführungsfrist entscheidend"
      (anchor receipt calendar .unknown (.found (some withFunds)) day13),
    finding "fremder-terminanbieter" [scheduledSource] "Abrede des direkten Zahlers mit einem fremden Anbieter verlagert den Fristbeginn"
      (anchor receipt calendar .unknown (.found (some wrongProvider)) day13),
    finding "identitaetskonflikt" [scheduledSource] "Dieselbe Vorgangskennung kann zu verschiedener Zeit Empfang und Mittelbereitstellung tragen"
      (anchor receipt calendar .unknown (.found (some aliasDeposit)) day13)]]

def package : Package := ⟨"payment-order-access","Zugang und kalenderbezogene Terminvereinbarungen nach § 675n BGB",cases⟩

end GermanLegalLean.BGB.PaymentOrderAccessCases
