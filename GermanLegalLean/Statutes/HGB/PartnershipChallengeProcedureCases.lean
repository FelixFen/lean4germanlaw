import GermanLegalLean.Statutes.HGB.PartnershipChallengeProcedure
import GermanLegalLean.Statutes.HGB.PartnershipResolutionDefectsCases

namespace GermanLegalLean.HGB.PartnershipChallengeProcedure
namespace Examples

def company : GeneralPartnership.Company :=
  let base := GeneralPartnership.Examples.ohg
  { base with partners := base.partners ++ [⟨"Toni Feld",.yes⟩] }

def resolution : PartnershipResolutionDefects.Resolution :=
  { PartnershipResolutionDefects.Examples.resolution with company := company }
def regional : Court := ⟨"LG Berlin II",.regional,"Berlin"⟩
def claimant : Partner := ⟨"Elena Kern",.yes⟩
def otherPartner : Partner := ⟨"Franz Linden",.no⟩
def thirdPartner : Partner := ⟨"Toni Feld",.no⟩

def proceeding : Proceeding :=
  ⟨resolution,"12 O 57/26",claimant.id,resolution.company.business.business.id,"Berlin",regional,
    .occurred ⟨date("2026-03-10"),0⟩,.occurred ⟨date("2026-03-10"),1000⟩,
    [claimant,otherPartner,thirdPartner],.yes,[otherPartner.id,thirdPartner.id]⟩

def localCourt : Proceeding := { proceeding with court := { regional with level := .local } }
def wrongDistrict : Proceeding := { proceeding with court := { regional with district := "Potsdam" } }
def unknownCourt : Proceeding := { proceeding with court := { regional with level := .unresolved } }
def wrongDefendant : Proceeding := { proceeding with defendantId := otherPartner.id }
def ordinaryRepresentative : Proceeding :=
  { proceeding with participants := [claimant,{ otherPartner with ordinaryRepresentation := .yes },thirdPartner] }
def disputedAuthority : Proceeding :=
  { proceeding with participants := [claimant,{ otherPartner with ordinaryRepresentation := .disputed },thirdPartner] }
def incompleteRepresentation : Proceeding := { proceeding with actualRepresentatives := [otherPartner.id] }
def noService : Proceeding := { proceeding with companyServed := .absent }
def backwardsService : Proceeding := { proceeding with companyServed := .occurred ⟨date("2026-03-09"),0⟩ }

def notice : PartnerNotice :=
  ⟨proceeding.docket,.yes,otherPartner.id,.occurred ⟨date("2026-03-11"),0⟩,.yes,.yes⟩
def otherNotice : PartnerNotice := { notice with recipient := thirdPartner.id }
def notices := [notice,otherNotice]
def lateNotice : PartnerNotice :=
  { otherNotice with sent := .occurred ⟨date("2026-03-14"),0⟩, withoutCulpableDelay := .no }
def prematureNotice : PartnerNotice := { otherNotice with sent := .occurred ⟨date("2026-03-09"),0⟩ }
def lateNotices := [notice,lateNotice]
def report : CourtInformation :=
  ⟨proceeding.docket,regional.id,.occurred ⟨date("2026-03-15"),0⟩,.yes⟩
def earlyReport : CourtInformation := { report with reported := .occurred ⟨date("2026-03-10"),2000⟩ }
def oversight : CourtOversight :=
  ⟨proceeding.docket,regional.id,.occurred ⟨date("2026-03-10"),2500⟩,.yes⟩
def noOversight : CourtOversight := { oversight with action := .absent }
def hearing : Hearing :=
  ⟨proceeding.docket,.occurred ⟨date("2026-06-11"),0⟩,.known (date("2026-06-11")),.no⟩
def prematureHearing : Hearing := { hearing with scheduled := .occurred ⟨date("2026-06-10"),0⟩ }
def properEarlyHearing : Hearing := { prematureHearing with groundsForEarlierHearing := .yes }
def unknownHearing : Hearing := { prematureHearing with firstDayAfterApplicableDeadline := .unknown }
def joinder : Joinder := ⟨"12 O 65/26",.yes,.yes,.yes⟩
def separateProceedings : Joinder := { joinder with joinedForHearingAndDecision := .no }
def unrelatedProceeding : Joinder := { joinder with sameDisputedResolution := .no }
def valuation : AssessmentOfValue := ⟨proceeding.docket,regional.id,500000,.yes,.yes,.yes⟩
def oneSidedValuation : AssessmentOfValue := { valuation with considersBothParties := .no }
def finalDecision : PartnershipResolutionDefects.Judgment :=
  { PartnershipResolutionDefects.Examples.finalDecision with
    becameFinal := .occurred ⟨date("2026-07-04"),0⟩ }

def finalEffect : JudgmentEffect := ⟨proceeding.docket,finalDecision,thirdPartner.id,.yes⟩
def nonfinalEffect : JudgmentEffect :=
  { finalEffect with judgment := PartnershipResolutionDefects.Examples.decisionNotFinal }
def dismissedEffect : JudgmentEffect :=
  { finalEffect with judgment := PartnershipResolutionDefects.Examples.dismissedDecision }
def outsiderEffect : JudgmentEffect := { finalEffect with subjectPartner := "Dritte Person", subjectBelongsToPartnership := .no }

set_option maxHeartbeats 800000

theorem venue_is_exclusive_by_court_level_and_seat : proceeding.competentCourt.established ∧
    localCourt.competentCourt.established false ∧ wrongDistrict.competentCourt.established false ∧
    !(unknownCourt.competentCourt.established || unknownCourt.competentCourt.established false) := by decide

theorem representation_preserves_company_as_defendant : proceeding.correctDefendant.established ∧
    wrongDefendant.correctDefendant.established false ∧ proceeding.representedByOtherPartners.established ∧
    ordinaryRepresentative.jointRepresentationRequired.established false ∧
    incompleteRepresentation.representedByOtherPartners.established false ∧
    !(disputedAuthority.jointRepresentationRequired.established ||
      disputedAuthority.jointRepresentationRequired.established false) := by decide

theorem prompt_notice_requires_service_and_each_other_partner : proceeding.noticeOwed.established ∧
    noService.noticeOwed.established false ∧ backwardsService.noticeOwed.established false ∧
    (proceeding.allOtherPartnersInformed notices).established ∧
    (proceeding.allOtherPartnersInformed [notice]).established false ∧
    (proceeding.allOtherPartnersInformed [notice,prematureNotice]).established false ∧
    (proceeding.allOtherPartnersInformed lateNotices).established false := by decide

theorem court_report_follows_actual_notice_and_oversight_is_separate :
    (report.complies proceeding notices).established ∧ (report.complies proceeding lateNotices).established ∧
    (report.complies proceeding [notice]).established false ∧ (earlyReport.complies proceeding notices).established false ∧
    (oversight.complies proceeding).established ∧ (noOversight.complies proceeding).established false := by decide

theorem hearing_after_deadline_allows_established_exception : (hearing.complies proceeding).established ∧
    (prematureHearing.complies proceeding).established false ∧ (properEarlyHearing.complies proceeding).established ∧
    !((unknownHearing.complies proceeding).established || (unknownHearing.complies proceeding).established false) := by decide

theorem matching_parallel_proceedings_must_share_hearing_and_decision :
    (joinder.required proceeding).established ∧ (joinder.complies proceeding).established ∧
    (separateProceedings.complies proceeding).established false ∧
    (unrelatedProceeding.required proceeding).established false := by decide

theorem both_sides_count_towards_equitable_value : (valuation.complies proceeding).established ∧
    (oneSidedValuation.complies proceeding).established false := by decide

theorem judgment_binds_other_partners_after_final_annulment : (finalEffect.bindsPartner proceeding).established ∧
    (nonfinalEffect.bindsPartner proceeding).established false ∧ (dismissedEffect.bindsPartner proceeding).established false ∧
    (outsiderEffect.bindsPartner proceeding).established false := by decide

private def row (id details : String) (p : Proceeding) (messages : List PartnerNotice := notices)
    (information : CourtInformation := report) (supervision : CourtOversight := oversight)
    (sitting : Hearing := hearing) (connection : Joinder := joinder)
    (value : AssessmentOfValue := valuation) (effect : JudgmentEffect := finalEffect) : BGB.PackageCase :=
  let check := p.resolution.company.assessment
  ⟨"hgb-partnership-challenge-procedure-" ++ id,details,[
    check.finding venueSource [venueSource] "Das zuständige Landgericht ist mit der Klage befasst" p.competentCourt,
    check.finding defendantSource [defendantSource] "Die Gesellschaft selbst ist Beklagte" p.correctDefendant,
    check.finding representationSource [representationSource] "Die übrigen Gesellschafter vertreten die Gesellschaft gemeinsam kraft Sonderregel"
      p.representedByOtherPartners,
    check.finding informPartnersSource [informPartnersSource] "Die Gesellschaft hat alle anderen Gesellschafter unverzüglich unterrichtet"
      (p.allOtherPartnersInformed messages),
    check.finding reportToCourtSource [reportToCourtSource] "Das Gericht wurde über die erfolgte Unterrichtung informiert"
      (information.complies p messages),
    check.finding courtOversightSource [courtOversightSource] "Das Gericht hat auf unverzügliche Unterrichtung hingewirkt"
      (supervision.complies p),
    check.finding hearingSource [hearingSource] "Der Verhandlungstermin wahrt die Sollvorgabe"
      (sitting.complies p),
    check.finding joinderSource [joinderSource] "Einschlägige Verfahren sind gleichzeitig zu verhandeln und zu entscheiden"
      (connection.complies p),
    check.finding valueSource [valueSource] "Das Gericht hat den Streitwert nach den gesetzlichen Maßstäben festgesetzt"
      (value.complies p),
    check.finding effectSource [effectSource] "Die Rechtskraft der Nichtigerklärung erstreckt sich auf den weiteren Gesellschafter"
      (effect.bindsPartner p)],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "regular" "Die OHG ist vor dem zuständigen Landgericht wirksam durch alle übrigen Gesellschafter vertreten. Die Nichtigerklärung wirkt auch gegenüber einem unbeteiligten Gesellschafter." proceeding,
  row "local-court" "Die Klage wurde am örtlichen Amtsgericht erhoben." localCourt,
  row "wrong-district" "Das Landgericht liegt außerhalb des Gesellschaftssitzbezirks." wrongDistrict,
  row "court-level-open" "Die Gerichtsebene ist im Sachverhalt ungeklärt." unknownCourt,
  row "wrong-defendant" "Die Klage richtet sich gegen einen anderen Gesellschafter." wrongDefendant,
  row "ordinary-representation" "Ein anderer Gesellschafter darf die OHG nach der allgemeinen Regel vertreten." ordinaryRepresentative,
  row "authority-disputed" "Die Vertretungsmacht eines weiteren Gesellschafters ist streitig." disputedAuthority,
  row "one-representative-missing" "Ein übriger Gesellschafter fehlt bei der nach § 113 erforderlichen gemeinschaftlichen Vertretung." incompleteRepresentation,
  row "not-served" "Bis zum Prüfzeitpunkt ist der Gesellschaft keine Anfechtungsklage zugestellt worden." noService,
  row "one-recipient-missing" "Die Gesellschaft hat nur einen der beiden anderen Gesellschafter unterrichtet." proceeding (messages := [notice]),
  row "claimant-sent-message" "Der Kläger informiert einen Mitgesellschafter auf eigene Rechnung." proceeding
    (messages := [notice,{ otherNotice with onCompanyBehalf := .no }]),
  row "late-notice" "Die Gesellschaft unterrichtet einen Mitgesellschafter verspätet und meldet anschließend die erfolgte Unterrichtung." proceeding (messages := lateNotices),
  row "premature-court-report" "Die Gesellschaft meldet die Unterrichtung vor deren tatsächlicher Durchführung." proceeding (information := earlyReport),
  row "court-inactive" "Das Gericht hat bis zum Prüfzeitpunkt keine Maßnahme ergriffen." proceeding (supervision := noOversight),
  row "hearing-too-soon" "Die Verhandlung findet ohne besonderen Grund vor Fristablauf statt." proceeding (sitting := prematureHearing),
  row "justified-early-hearing" "Ein anerkannter Ausnahmegrund rechtfertigt den früheren Termin." proceeding (sitting := properEarlyHearing),
  row "hearing-deadline-open" "Der Ablauf der maßgeblichen Klagefrist steht noch nicht fest." proceeding (sitting := unknownHearing),
  row "separate-related-proceedings" "Zwei Anfechtungen zum selben Streitgegenstand werden getrennt verhandelt." proceeding (connection := separateProceedings),
  row "unrelated-proceeding" "Die andere Anfechtung betrifft einen anderen Streitgegenstand." proceeding (connection := unrelatedProceeding),
  row "one-sided-valuation" "Die Bemessung berücksichtigt ausschließlich die Bedeutung der Sache für den Kläger." proceeding (value := oneSidedValuation),
  row "nonfinal-judgment" "Eine Nichtigerklärung ist ergangen, aber noch nicht rechtskräftig." proceeding (effect := nonfinalEffect),
  row "dismissed-challenge" "Die Anfechtungsklage wurde rechtskräftig abgewiesen." proceeding (effect := dismissedEffect),
  row "outsider" "Die geprüfte Person gehört nicht zum Gesellschafterkreis." proceeding (effect := outsiderEffect)
]

end Examples

def package : BGB.Package :=
  ⟨"partnership-challenge-procedure","Gericht, Ablauf und Rechtskraft der Anfechtungsklage nach § 113 HGB",Examples.cases⟩

end GermanLegalLean.HGB.PartnershipChallengeProcedure
