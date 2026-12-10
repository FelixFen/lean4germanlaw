import GermanLegalLean.Statutes.BGB.FractionalPartitionSettlement
import GermanLegalLean.Statutes.BGB.FractionalPartitionDistributionCases

namespace GermanLegalLean.BGB.FractionalPartitionSettlementCases

open FractionalCommunity FractionalPartitionDemand FractionalPartitionDistribution FractionalPartitionSettlement
open FractionalCommunityCases (club common event regime portions charge following succession openIssue landCase landKey landTerms newOwners)
open FractionalPartitionDemandCases (ordinaryDemand ordinaryDissolution)
open FractionalPartitionDistributionCases (standardSale fractions equals plan)
open Std.Internal (Rat mkRat)

def closure : PartitionProceeding := ⟨common,"Aufhebung am Birkenweg",event "Beginn der Aufhebung" 24,30,.yes⟩
def secured : OutstandingDebt := ⟨"Handwerkerforderung HW4","Werkunternehmer",.yes,30,.found 9000,"EUR-Cent"⟩
def commonClaim : JointSettlement := ⟨closure,secured,club,event "Begründung der Handwerkerschuld" 30,
  .yes,{charge with reviewedAt := 30},club,regime .expenses,.directCharge .yes⟩
def loanEvent := event "Gemeinsam aufgenommenes Darlehen für Z14" 28
def commonLoan : JointSettlement := {commonClaim with
  originalJointDebtors := {club with asOf := 28}
  incurred := loanEvent
  basis := .financing loanEvent .yes}
def saleNeed : DebtSaleNeed := ⟨closure.id,secured.id,common,30,.found 3000,"EUR-Cent",.yes,.yes,standardSale,.pledgeProcedure⟩
def privateClaim : SeparateSettlement := ⟨closure,⟨"Anspruch zwischen Teilhabern", "Ida",.yes,30,.found 24000,"EUR-Cent"⟩,
  "Kai",.yes,.yes,.found 17000⟩
def privateNeed : DebtorsShareSale := ⟨{saleNeed with debtId := privateClaim.outstanding.id},"Kai",.yes⟩

def transfer : SettlementSuccessor := ⟨club,following,"Ida","Mina",succession.retainedShare,succession.transfer,.particular,.yes,.nonLand .yes⟩
def kai : MemberDemand := {ordinaryDemand with participant := "Kai", atTime := 41}
def continuingJoint : JointSettlement := {commonClaim with proceeding.reviewedAt := 41, outstanding.asOf := 41}
def continuingPrivate : SeparateSettlement := {privateClaim with
  proceeding.reviewedAt := 41
  outstanding.asOf := 41
  outstanding.onBehalfOf := "Kai"
  participantDebtor := "Ida"}
def titleRegister : SuccessorDebtRegister := {
  succession := landTerms.succession
  claim := continuingPrivate.outstanding.id
  claimant := "Kai"
  kind := .participantDebt
  registry := ⟨some ⟨event "Eingetragener Berichtigungsanspruch" 39, landKey.subject, succession.retainedShare,
    .partitionClaim continuingPrivate.outstanding.id,.yes⟩,.yes⟩
}
def landTransition : SettlementSuccessor := {transfer with
  previous := landCase.previous
  current := landCase.following
  property := .registeredLand titleRegister}
def registeredPrivate : SeparateSettlement := {continuingPrivate with proceeding.key := landKey}
def kaiAtLand : MemberDemand := {kai with key := landKey}
def allocation : AllocatedObject := ⟨closure,"Zugeteiltes Bauteil I","Ida",event "Zuteilung einer konkreten Sache" 30,
  .yes,"Bruch am Bauteil",.physicalDefect .yes,.found 30⟩
def atFifth (value : Rat) : Guard := .check "Anteilige Gewährleistung zu einem Fünftel" (value == mkRat 1 5)

set_option maxRecDepth 27000
set_option maxHeartbeats 110000000

theorem a_proved_charge_or_its_documented_financing_can_be_cleared_in_partition :
    (commonClaim.mayRequireSatisfaction ordinaryDemand club ordinaryDissolution).established ∧
    (commonLoan.mayRequireSatisfaction ordinaryDemand club ordinaryDissolution).established ∧
    ({commonClaim with jointLiabilityOfOriginalParticipants := .no}.mayRequireSatisfaction ordinaryDemand club ordinaryDissolution).established false ∧
    ({commonClaim with charge.kind := .solelyPersonal}.mayRequireSatisfaction ordinaryDemand club ordinaryDissolution).established false ∧
    openIssue ({commonLoan with basis := .financing loanEvent .unknown}.mayRequireSatisfaction ordinaryDemand club ordinaryDissolution) := by decide +kernel

theorem sale_is_confined_to_the_shortfall_and_to_an_actual_section_753_route :
    (commonClaim.requiresSale saleNeed ordinaryDemand club ordinaryDissolution (equals 6000)).established ∧
    (commonClaim.requiresSale {saleNeed with basis.natural := .plan plan} ordinaryDemand club ordinaryDissolution (equals 6000)).established ∧
    (commonClaim.requiresSale {saleNeed with fundsAlreadyAvailable := .found 9000} ordinaryDemand club ordinaryDissolution (equals 0)).established false ∧
    (commonClaim.requiresSale {saleNeed with debtId := "Andere Forderung"} ordinaryDemand club ordinaryDissolution (equals 6000)).established false ∧
    (commonClaim.requiresSale {saleNeed with procedure := .compulsoryAuction} ordinaryDemand club ordinaryDissolution (equals 6000)).established false := by decide +kernel

theorem the_other_members_debt_can_use_only_the_debtors_part :
    (privateClaim.mayRequireSatisfaction ordinaryDemand club ordinaryDissolution).established ∧
    (privateClaim.appliedFromTheDebtorsPart ordinaryDemand club ordinaryDissolution (equals 17000)).established ∧
    (privateClaim.appliedFromTheDebtorsPart ordinaryDemand club ordinaryDissolution (equals 24000)).established false ∧
    (privateClaim.requiresSale privateNeed ordinaryDemand club ordinaryDissolution (equals 14000)).established ∧
    (privateClaim.requiresSale {privateNeed with proceedsAllocatedToThisDebtorsPart := .no} ordinaryDemand club
      ordinaryDissolution (equals 14000)).established false ∧
    ({privateClaim with claimBasedOnThisCommunity := .no}.mayRequireSatisfaction ordinaryDemand club ordinaryDissolution).established false ∧
    openIssue ({privateClaim with debtorAvailablePart := .unknown}.appliedFromTheDebtorsPart ordinaryDemand club ordinaryDissolution (equals 17000)) := by decide +kernel

theorem corresponding_successor_effects_preserve_the_particular_claim_and_acquired_share :
    (continuingJoint.againstSuccessor transfer kai ordinaryDissolution (regime .dissolution following)).established ∧
    (continuingPrivate.againstSuccessor transfer kai ordinaryDissolution (regime .dissolution following)).established ∧
    ({continuingPrivate with participantDebtor := "Fremde Person"}.againstSuccessor transfer kai
      ordinaryDissolution (regime .dissolution following)).established false ∧
    openIssue (continuingPrivate.againstSuccessor {transfer with property := .unknown} kai ordinaryDissolution
      (regime .dissolution following)) := by decide +kernel

theorem an_adverse_partition_claim_against_a_land_successor_requires_its_own_entry :
    (registeredPrivate.againstSuccessor landTransition kaiAtLand
      (regime .dissolution landCase.previous) (regime .dissolution landCase.following)).established ∧
    (registeredPrivate.againstSuccessor {landTransition with property := .registeredLand {titleRegister with registry := ⟨none,.yes⟩}}
      kaiAtLand (regime .dissolution landCase.previous) (regime .dissolution landCase.following)).established false ∧
    openIssue (registeredPrivate.againstSuccessor {landTransition with property := .registeredLand {titleRegister with registry := {}}}
      kaiAtLand (regime .dissolution landCase.previous) (regime .dissolution landCase.following)) := by decide +kernel

theorem a_known_defect_triggers_the_other_participants_individual_warranty_share :
    (allocation.warrantyRatio "Kai" club club ordinaryDissolution fractions portions atFifth).established ∧
    ({allocation with defect := .defectOfTitle .yes}.warrantsAsSeller "Liv" club ordinaryDissolution).established ∧
    (allocation.warrantsAsSeller "Ida" club ordinaryDissolution).established false ∧
    ({allocation with defect := .noDefect .yes}.warrantsAsSeller "Kai" club ordinaryDissolution).established false ∧
    openIssue ({allocation with defect := .unknown}.warrantsAsSeller "Kai" club ordinaryDissolution) := by decide +kernel

private def result (id description : String) (sources : List String) (guard : Guard) : Branch String :=
  ⟨id,sources,common.subject,description,guard,none⟩

private def checkCase (id description : String) (time : Tick) (findings : List (Branch String)) : PackageCase :=
  ⟨id,description,findings,some time,[],[]⟩

def cases : List PackageCase := [
  checkCase "755-GEMEINSAME-SCHULD" "Die drei damaligen Teilhaber haften gemeinsam für einen gemeinschaftlichen Aufwand. Ein Vergleich betrifft das eigens zur Erfüllung des Aufwands aufgenommene Darlehen. Restschuld sind 90 Euro." 30 [
    result "einstand-fuer-erhaltung" "Die Teilhaber können die Zahlung der gemeinschaftsbezogenen Gesamtschuld aus dem gemeinsamen Vermögen verlangen." [commonDebtSource]
      (commonClaim.mayRequireSatisfaction ordinaryDemand club ordinaryDissolution),
    result "zweckdarlehen" "Die Schuld aus dem konkret zur Erfüllung der Last aufgenommenen Darlehen kann berichtigt werden." [coveringDebtSource]
      (commonLoan.mayRequireSatisfaction ordinaryDemand club ordinaryDissolution),
    result "privatausgabe" "Eine reine Privatausgabe trägt den Anspruch aus der gemeinschaftlichen Kostentragung." [commonDebtSource]
      ({commonClaim with charge.kind := .solelyPersonal}.mayRequireSatisfaction ordinaryDemand club ordinaryDissolution),
    result "fremdes-darlehen" "Die Schuld aus einem zu einem anderen Zweck aufgenommenen Darlehen kann nach dieser Finanzierungsregel berichtigt werden." [coveringDebtSource]
      ({commonLoan with basis := .financing loanEvent .no}.mayRequireSatisfaction ordinaryDemand club ordinaryDissolution)],
  checkCase "755-UMFANG-DES-VERKAUFS" "Von 90 Euro Restschuld sind 30 Euro aus vorhandenen gemeinsamen Mitteln gedeckt. Für einen verbliebenen Teil der Sachen ist eine Naturalteilung möglich. Der Verkauf des notwendigen Teils richtet sich nach dem rechtlich geprüften Verfahren." 30 [
    result "verwertungsbedarf-60" "Der Verkauf dient der Deckung der verbleibenden 60 Euro." [saleForDebtSource,saleSource]
      (commonClaim.requiresSale saleNeed ordinaryDemand club ordinaryDissolution (equals 6000)),
    result "teilung-des-rests" "Eine mögliche Teilung in Natur ändert in diesem Fall den Verwertungsbedarf von 60 Euro zur vorherigen Berichtigung nicht." [saleForDebtSource]
      (commonClaim.requiresSale {saleNeed with basis.natural := .plan plan} ordinaryDemand club ordinaryDissolution (equals 6000)),
    result "keine-luecke" "Auch bei vollständiger Deckung aus vorhandenen Mitteln besteht der Verkaufsbedarf von 60 Euro fort." [saleForDebtSource]
      (commonClaim.requiresSale {saleNeed with fundsAlreadyAvailable := .found 9000} ordinaryDemand club ordinaryDissolution (equals 6000)),
    result "falsches-verfahren" "Die belegte Verkaufsnotwendigkeit reicht aus für eine Zwangsversteigerung der geprüften beweglichen Sache." [saleForDebtSource]
      (commonClaim.requiresSale {saleNeed with procedure := .compulsoryAuction} ordinaryDemand club ordinaryDissolution (equals 6000))],
  checkCase "755-756-SONDERNACHFOLGE" "Kai macht den Anspruch bei der Aufhebung geltend. Mina ist in denselben Anteil nachgefolgt. Geprüft werden die ursprüngliche Gesamtschuld und eine davon getrennte Forderung gegen die ursprüngliche Teilhaberin Ida." 41 [
    result "urspruengliche-gesamtschuld" "Die Voraussetzungen für die Berichtigung der ursprünglichen Gesamtschuld können im geprüften Fall anlässlich der Sondernachfolge geltend gemacht werden." [successorShareSource]
      (continuingJoint.againstSuccessor transfer kai ordinaryDissolution (regime .dissolution following)),
    result "fortwirkende-teilhaberschuld" "Auch die Berichtigung der konkreten Teilhaberschuld kann im geprüften Fall gegen die Sondernachfolgerin geltend gemacht werden." [referredEffectsSource,successorShareSource]
      (continuingPrivate.againstSuccessor transfer kai ordinaryDissolution (regime .dissolution following)),
    result "fremder-schuldner" "Die Zuweisung einer fremden Schuld trägt den Berichtigungsanspruch gegen Mina." [referredEffectsSource]
      ({continuingPrivate with participantDebtor := "Fremde Person"}.againstSuccessor transfer kai ordinaryDissolution
        (regime .dissolution following)),
    result "richtiger-grundbucheintrag" "Die Berichtigung der Teilhaberschuld kann beim Grundstücksmiteigentum nach der konkret zugeordneten Eintragung gegen die Sondernachfolgerin geltend gemacht werden."
      [referredEffectsSource,OwnershipProtectionAndCoownership.successorDebtsSource]
      (registeredPrivate.againstSuccessor landTransition kaiAtLand (regime .dissolution landCase.previous)
        (regime .dissolution landCase.following)),
    result "fehlende-anspruchseintragung" "Die Wirkung gegen die Sondernachfolgerin ist auch bei sicher fehlender Eintragung des konkreten Berichtigungsanspruchs belegt."
      [referredEffectsSource,OwnershipProtectionAndCoownership.successorDebtsSource]
      (registeredPrivate.againstSuccessor {landTransition with property := .registeredLand {titleRegister with registry := ⟨none,.yes⟩}}
        kaiAtLand (regime .dissolution landCase.previous) (regime .dissolution landCase.following))],
  checkCase "756-GRENZE-DES-SCHULDNERTEILS" "Aus genau dieser Gemeinschaft schuldet Kai Ida 240 Euro. Kais zur Berichtigung verfügbarer Anteil hat einen Wert von 170 Euro. Für die Berichtigung stehen darin 30 Euro liquide Mittel zur Verfügung." 30 [
    result "anspruchsgrund" "Ida kann die Berichtigung ihrer Forderung aus Kais Anteil verlangen." [individualDebtSource]
      (privateClaim.mayRequireSatisfaction ordinaryDemand club ordinaryDissolution),
    result "aus-dem-anteil" "Im konkreten Fall werden bis zu 170 Euro aus Kais Anteil berichtigt." [individualDebtSource]
      (privateClaim.appliedFromTheDebtorsPart ordinaryDemand club ordinaryDissolution (equals 17000)),
    result "gesamtschuld-aus-anteil" "Der verfügbare Schuldnerteil deckt die gesamten 240 Euro." [individualDebtSource]
      (privateClaim.appliedFromTheDebtorsPart ordinaryDemand club ordinaryDissolution (equals 24000)),
    result "verwertungsbedarf-140" "Nach Abzug der 30 Euro folgt aus dem zu berichtigenden Teil ein Verkaufsbedarf im Umfang von 140 Euro." [referredEffectsSource,saleForDebtSource]
      (privateClaim.requiresSale privateNeed ordinaryDemand club ordinaryDissolution (equals 14000)),
    result "fremde-erloeszuweisung" "Auch für den zu belegten fremden Ansprüchen gehörenden Erlösteil trägt die geltend gemachte Verwertung."
      [referredEffectsSource] ({privateClaim with debtorAvailablePart := .found 17000}.requiresSale
        {privateNeed with proceedsAllocatedToThisDebtorsPart := .no} ordinaryDemand club ordinaryDissolution (equals 14000)),
    result "sachfremde-forderung" "Auch eine aus einem fremden Verhältnis stammende Forderung darf bei der Teilung aus Kais Anteil berichtigt werden." [individualDebtSource]
      ({privateClaim with claimBasedOnThisCommunity := .no}.mayRequireSatisfaction ordinaryDemand club ordinaryDissolution)],
  checkCase "757-ZUTEILUNG-UND-EINZELQUOTE" "Ida bekommt bei der Aufhebung ein bestimmtes Bauteil. Der Sachmangel, ein gesondert modellierter Rechtsmangel und eine offene Mangelakte werden verglichen. Kai hält ein Fünftel." 30 [
    result "sachmangel-anteil" "Für den Sachmangel eröffnet die Zuteilung die Gewährleistung entsprechend der des Verkäufers zu Kais Quote von einem Fünftel." [allocationWarrantySource]
      (allocation.warrantyRatio "Kai" club club ordinaryDissolution fractions portions atFifth),
    result "rechtsmangel" "Der konkret zugeordnete Rechtsmangel eröffnet auch die Gewährleistung des anderen Teilhabers." [allocationWarrantySource]
      ({allocation with defect := .defectOfTitle .yes}.warrantsAsSeller "Liv" club ordinaryDissolution),
    result "eigene-zuteilung" "Ida schuldet sich selbst Gewährleistung für die eigene Zuteilung." [allocationWarrantySource]
      (allocation.warrantsAsSeller "Ida" club ordinaryDissolution),
    result "unbekannter-mangel" "Trotz offener Mangelakte ist die Gewährleistung bereits belegt." [allocationWarrantySource]
      ({allocation with defect := .unknown}.warrantsAsSeller "Kai" club ordinaryDissolution)]
]

def package : Package := ⟨"fractional-partition-settlement","Schuldberichtigung und Gewährleistung bei Teilung",cases⟩

end GermanLegalLean.BGB.FractionalPartitionSettlementCases
