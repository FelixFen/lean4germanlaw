import GermanLegalLean.Statutes.BGB.PartnershipPartnerLiability

namespace GermanLegalLean.Verification.IndependentPartnershipPartnerLiability

open GermanLegalLean GermanLegalLean.BGB PartnershipFormationAndSeat
open PartnershipChangesAndAssets PartnershipPartnerLiability
open PerformanceBreach (Occurrence)
open Obligations (Datum)
open MortgageEstablishmentAndScope (Money)

set_option maxRecDepth 16000
set_option maxHeartbeats 99000000

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := unresolved g && g.gaps.any (·.evidence == Evidence.disputed)
private def r : Ref := ⟨"Nordquell-Radwerkstatt-GbR","Konkret vereinbarte gemeinsame Werkstatt NW4"⟩
private def unrelated : Ref := ⟨r.company,"Ein anderer Gesellschaftsvertrag einer gleichnamigen Werkstatt"⟩
private def creditor := "Sarah Lenz"
private def e (label : String) (atTime : Tick) : Occurrence := ⟨label,atTime,.yes⟩
private def founded : Formation :=
  ⟨r,e "Wirksamer Gesellschaftsvertrag Nordquell" 80,["Arda","Bente"],"Gemeinsame Fahrradwerkstatt",350,.yes,.yes,.yes⟩
private def will : ActualWill :=
  ⟨r,e "Alle wollen als Gesellschaft selbst teilnehmen" 90,.yes,.unknown,.yes,.no,.unknown⟩
private def formed : Company := ⟨founded,.found (some will),.found none⟩
private def unknownWill := {formed with actual := .unknown}
private def pureInternal : Company := ⟨founded,.found (some {will with
  establishedIn := e "Ausdrückliche und weiterhin wirksame reine Innengestaltung" 94
  participationAsSociety := .no
  servesOnlyRelationsAmongMembers := .yes}),.found none⟩
private def members (atTime : Tick) : Members := ⟨r,atTime,founded.founders,.yes⟩
private def act : PublicParticipation :=
  ⟨r,e "Von sämtlichen Partnern zugestimmte Eröffnung eines Gesellschaftskontos" 110,members 110,.yes,.yes,.unknown⟩
private def entry : Registration := ⟨r,.society,"Amtsgericht bestehender Gesellschaftssitz","GsR 524",
  e "Rechtlich wirksame Eintragung der genau bezeichneten GbR" 120,.yes,.found 350,.yes,.yes,.unknown⟩
private def m : Matter := ⟨formed,.found (some act),.unknown,{}⟩
private def registeredNoSeparateWill : Matter := ⟨unknownWill,.unknown,.entered entry,{}⟩
private def registeredUnknownContinuance : Matter :=
  {registeredNoSeparateWill with registration := .entered {entry with remainsEnteredThrough := .unknown}}
private def provedParticipationNoSeparateWill : Matter := {m with company := unknownWill}
private def internalMatter : Matter := ⟨pureInternal,.found none,.notEntered r .society 140 .yes,{}⟩

private def k : ClaimKey := ⟨r,"Bindender Betriebsmittelkredit C4",creditor,"Eigenständige offene Hauptforderung dieses Kredits"⟩
private def debtAt (atTime : Tick) : Debt := ⟨k,
  ⟨r,k.obligation,e "Betriebsmittelkredit wird als Schuld der Gesellschaft bindend" atTime,
    .debtAgainstCompany creditor .yes,.yes,.yes,.unknown,.yes⟩,.stillExists r atTime .yes⟩
private def debt := debtAt 140
private def member (who : String) (atTime : Tick) (answer : Evidence := .yes) : MemberAt := ⟨r,who,atTime,answer⟩
private def outstanding : Outstanding := ⟨k,240,.yes⟩
private def ordinary (who : String) : Exposure := ⟨debt,who,member who 240,.existingMember (member who 140),outstanding,.statutory .yes⟩
private def bente := ordinary "Bente"
private def arda := ordinary "Arda"
private def internalQuota : PrivateExclusion := ⟨k,"Bente","Innenquotenabrede begrenzt Bentes Leistung auf 300 EUR",.yes,.yes⟩
private def borrowedPersonally := {debt with createdPosition := {debt.createdPosition with origin := .acquiredByCompany .yes}}

/-- Positive Ausgangshaftung und ihre genau bestimmte Adressatenstellung. -/
theorem a_real_company_debt_and_individual_membership_are_necessary_but_an_internally_fixed_quota_is_ineffective :
    (bente.at m 240).established ∧
    (internalQuota.ineffectiveFor bente m 240).established ∧
    ({internalQuota with creditorIsThirdPartyToTheClause := .no}.ineffectiveFor bente m 240).established false ∧
    unresolved ({internalQuota with creditorIsThirdPartyToTheClause := .unknown}.ineffectiveFor bente m 240) ∧
    ({bente with debt := borrowedPersonally}.at m 240).established false ∧
    ({bente with current := member "Bente" 240 .no}.at m 240).established false ∧
    unresolved (bente.at internalMatter 240) :=
  by decide +kernel

/-- Selbständig belegte Wege zur Außenentstehung. -/
theorem proved_entry_or_proved_unanimous_participation_suffices_without_a_separate_intent_record :
    (bente.at registeredNoSeparateWill 240).established ∧
    (bente.at registeredUnknownContinuance 240).established ∧
    (bente.at provedParticipationNoSeparateWill 240).established :=
  by decide +kernel

private def accession : Accession :=
  ⟨r,"Cem",e "Tatsächlicher rechtlicher Beitritt von Cem" 170,.yes,member "Cem" 169 .no,
    member "Cem" 170,.yes,.unknown⟩
private def cem : Exposure := ⟨debt,"Cem",member "Cem" 240,.entrant accession,outstanding,.statutory .yes⟩
private def newDebt := {cem with debt := debtAt 180}
private def notYetAdmitted := {cem with route := .entrant {accession with operativeMembershipAccession := .no}}
private def equalDebt := {cem with debt := debtAt 170}
private def identicalDebtAndEntry :=
  {cem with route := .entrant {accession with joined := e debt.created.name 170}}

theorem actual_entry_in_the_same_existing_partnership_needs_debt_before_accession_instead_of_a_guess_from_the_marker :
    (cem.at m 240).established ∧
    (newDebt.at m 240).established false ∧
    (notYetAdmitted.at m 240).established false ∧
    unresolved (equalDebt.at m 240) ∧
    ({equalDebt with route := .entrant {accession with earlierDebtAtSharedTime := .yes}}.at m 240).established ∧
    disputed (identicalDebtAndEntry.at m 240) :=
  by decide +kernel

private def d : Demand := ⟨k,"Cem",e "Sarah nimmt Cem in Anspruch" 210,240,.yes⟩
private def limitation : CompanyDefence :=
  ⟨k,"Fortbestehende Gesellschaftseinrede für genau die Klageposition", "Cem",240,.defence,.yes,.yes⟩
private def personal := {limitation with independentOfThatPersonsPrivateStatus := .no}
private def extinguished := {cem with outstanding := {outstanding with stillLegallyOwedInThisExtent := .no}}
private def completelyDifferentPart := {limitation with claim := { k with scope := "Nicht geltend gemachte Sonderzinsen" }}
private def duplicatedInvocation := {d with invocation := e accession.joined.name 210}

theorem derivative_defences_belong_to_the_same_precise_claim_and_do_not_require_the_claim_still_to_exist :
    (limitation.usable d cem m).established ∧
    (personal.usable d cem m).established false ∧
    (completelyDifferentPart.usable d cem m).established false ∧
    unresolved ({limitation with companyMayRaiseItInThisExtent := .unknown}.usable d cem m) ∧
    (extinguished.at m 240).established false ∧
    (limitation.usable d extinguished m).established :=
  by decide +kernel

theorem the_same_occurrence_cannot_be_both_accession_and_later_assertion :
    disputed (limitation.usable duplicatedInvocation cem m) :=
  by decide +kernel

private def setOff : CompanyPower := ⟨k,"Eigenes bestimmtes Aufrechnungsrecht der Gesellschaft",r,240,.setOff,.yes⟩
private def ownAvoidance := {setOff with kind := .avoidance}
private def futureOnly := {setOff with kind := .other "Kündigung allein weiterer Lieferungen" .no}
private def exactWithdrawal := {setOff with kind := .other "Wirksames Rücktrittsrecht zu genau dieser Lieferung" .yes}

theorem withholding_preserves_the_concrete_current_company_power_and_does_not_create_it_for_the_member :
    (setOff.partnerMayWithhold d cem m).established ∧
    (ownAvoidance.partnerMayWithhold d cem m).established ∧
    (exactWithdrawal.partnerMayWithhold d cem m).established ∧
    (futureOnly.partnerMayWithhold d cem m).established false ∧
    ({setOff with holder := unrelated}.partnerMayWithhold d cem m).established false ∧
    ({setOff with stillExistsInAnsehungOfThisExactDebt := .no}.partnerMayWithhold d cem m).established false ∧
    unresolved ({setOff with stillExistsInAnsehungOfThisExactDebt := .unknown}.partnerMayWithhold d cem m) :=
  by decide +kernel

private def account : JointAccount := ⟨debt,[arda,bente],240,.yes⟩
private def paid : AccountingPayment := ⟨k,
  ⟨k.obligation,"Bentes schuldbefreiende Teilzahlung",creditor,"Bente",e "Abgerechnete Teilzahlung" 200,
    .found 200,.performance,.part 600 "EUR",.yes⟩,member "Bente" 200⟩
private def amount (n : Nat) : Money := ⟨n,"EUR"⟩
private def books : BalanceReview := ⟨account,amount 1900,[paid],.yes,.yes⟩

theorem once_only_600_of_1900_has_a_remaining_balance_of_1300_and_irrelevant_payments_cannot_be_counted :
    (books.remaining m).map (·.units) = some 1300 ∧
    disputed ({books with payments := [paid,paid]}.accounted m) ∧
    ({books with payments := [{paid with key := {k with obligation := "Andere Kreditnummer"}}]}.accounted m).established false ∧
    ({books with payments := [{paid with transaction := {paid.transaction with
        payingDebtor := "Nicht als Gesamtschuldner festgestellter Gast"}}]}.remaining m).isNone :=
  by decide +kernel

private def t : Title := ⟨k,"Rechtlich zugeordneter vollstreckbarer Titel C4",.company r,e "Titel tatsächlich ausgefertigt" 225,.yes⟩
private def societyTarget : EnforcementQuestion := ⟨k,.company r,"Konkrete gesellschaftseigene Werkbank",240,.yes,.found (some t)⟩
private def personTarget : EnforcementQuestion := ⟨k,.partner r "Bente","Privatkonto Bente",240,.yes,.found (some t)⟩
private def personalTitle := {t with directedAgainst := .partner r "Bente"}

theorem attribution_to_the_titled_debtor_and_the_enforcement_asset_is_independent_of_personal_liability :
    (societyTarget.companyTitleRequirementMet m).established ∧
    (personTarget.companyTitleCannotReachPartner m).established ∧
    (personTarget.companyTitleRequirementMet m).established false ∧
    ({societyTarget with attempted := .found (some personalTitle)}.companyTitleRequirementMet m).established false ∧
    unresolved ({societyTarget with ownershipForThisTarget := .unknown}.companyTitleRequirementMet m) ∧
    ({societyTarget with attempted := .found (some {t with enforceableAtEvaluation := .no})}.companyTitleRequirementMet m).established false ∧
    ({societyTarget with attempted := .found (some {t with claim := {k with creditor := "Fremde Titelgläubigerin"}})}.companyTitleRequirementMet m).established false :=
  by decide +kernel

private def creditorRefusesTheClaimedExtent : CreditorAgreement :=
  ⟨k,"Bente",e "Sarah akzeptiert eine begrenzte Haftung im streitigen Darlehen" 190,240,.yes,.no⟩
private def bounded := {bente with extentBasis := .creditorAgreement creditorRefusesTheClaimedExtent}
private def agreementForForeignDebt := {creditorRefusesTheClaimedExtent with key := {k with obligation := "Anderer Kredit"}}

/-- Die tatsächlich wirksame Außenabrede betrifft nur die bezeichnete Prüfposition. -/
theorem the_same_statutory_posture_can_support_the_default_but_not_the_disclaimed_personal_extent :
    (bounded.statutoryOutstanding m 240).established ∧
    (bounded.at m 240).established false ∧
    (arda.at m 240).established ∧
    unresolved ({bente with extentBasis := .unknown}.at m 240) ∧
    unresolved ({bente with extentBasis := .creditorAgreement agreementForForeignDebt}.at m 240) ∧
    ({bente with extentBasis := .creditorAgreement {creditorRefusesTheClaimedExtent with thisExactExtentRemainsPersonallyOwed := .yes}}.at m 240).established :=
  by decide +kernel

private def aliasDebtAtExternalParticipation := {debt with createdPosition := {debt.createdPosition with
  recognized := e act.action.name 140}}

private def sameExternalAndDebtEvent : Matter := {m with participation := .found (some
  {act with action := e act.action.name 140, authority := members 140})}
private def foundNoEarlierExternalEvents := {internalMatter with historicalCoverage := ⟨.unknown,.found 140,.found 140⟩}
private def missingRegistryHistory := {foundNoEarlierExternalEvents with
  historicalCoverage.registrationCheckedThrough := .unknown}

theorem same_external_and_debt_event_may_apply_in_two_roles_but_different_dates_are_disputed :
    disputed ({bente with debt := aliasDebtAtExternalParticipation}.at m 240) ∧
    ({bente with debt := aliasDebtAtExternalParticipation}.at sameExternalAndDebtEvent 240).established :=
  by decide +kernel

theorem no_external_formation_requires_both_complete_historical_exclusions :
    (bente.at foundNoEarlierExternalEvents 240).established false ∧
    unresolved (bente.at missingRegistryHistory 240) ∧
    unresolved (bente.at internalMatter 240) :=
  by decide +kernel

#print axioms no_external_formation_requires_both_complete_historical_exclusions
#print axioms the_same_statutory_posture_can_support_the_default_but_not_the_disclaimed_personal_extent
#print axioms same_external_and_debt_event_may_apply_in_two_roles_but_different_dates_are_disputed

#print axioms a_real_company_debt_and_individual_membership_are_necessary_but_an_internally_fixed_quota_is_ineffective
#print axioms proved_entry_or_proved_unanimous_participation_suffices_without_a_separate_intent_record
#print axioms actual_entry_in_the_same_existing_partnership_needs_debt_before_accession_instead_of_a_guess_from_the_marker
#print axioms derivative_defences_belong_to_the_same_precise_claim_and_do_not_require_the_claim_still_to_exist
#print axioms the_same_occurrence_cannot_be_both_accession_and_later_assertion
#print axioms withholding_preserves_the_concrete_current_company_power_and_does_not_create_it_for_the_member
#print axioms once_only_600_of_1900_has_a_remaining_balance_of_1300_and_irrelevant_payments_cannot_be_counted
#print axioms attribution_to_the_titled_debtor_and_the_enforcement_asset_is_independent_of_personal_liability

end GermanLegalLean.Verification.IndependentPartnershipPartnerLiability
