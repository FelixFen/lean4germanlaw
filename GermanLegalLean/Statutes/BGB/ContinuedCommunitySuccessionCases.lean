import GermanLegalLean.Statutes.BGB.ContinuedCommunitySuccession
import GermanLegalLean.Statutes.BGB.ContinuedCommunityEntryCases

namespace GermanLegalLean.BGB.ContinuedCommunitySuccessionCases

open FamilySupport CommunityAssetHoldings CommunityJointManagement ContinuedCommunityEntry ContinuedCommunityRefusal ContinuedCommunityAssets
open ContinuedCommunitySuccession
open ContinuedCommunityEntryCases (fixture)

private def survivor := fixture.death.survivor
private def deceased := fixture.death.whoDied
private def common := "Gemeinsames Kind C7"
private def other := "Kind aus anderer Beziehung T7"
private def estate := fixture.death.estateId
private def former := fixture.death.former
private def clock : RefusalClock := ⟨former.agreement.contract.id,survivor,.known 416,.known 420,
  .no,.no,some 420,none,.yes,⟨420,462,.sixWeeks,.yes,.no,none,.unknown⟩⟩
private def caseFile : RefusalReview := ⟨fixture,clock,.none .yes,.none .yes⟩
private def continuing : ActiveContinuation := ⟨caseFile,.none .yes,"Fortgesetztes Gesamtgut J8",.yes⟩
private def grandchild := "Gemeinsames Enkelkind E3"
private def otherParticipant := "Gemeinsame anteilsberechtigte Person R2"
private def initialShare : ContinuedInterest := ⟨continuing.continuedPool,common,"Anteil J6",.atFirstDeath,.yes⟩
private def remainingShare : ContinuedInterest := ⟨continuing.continuedPool,otherParticipant,"Anteil M1",
  .earlierReplacement "Anteil M1" (.known 465) .yes,.yes⟩
private def exit : DescendantExit := ⟨continuing,initialShare,.known 550,.yes,.unknown,⟨[remainingShare],.yes⟩⟩
private def noRemaining : DescendantExit := {exit with priorPositions := ⟨[],.yes⟩}
private def remainingUnknown : DescendantExit := {exit with priorPositions := ⟨[],.unknown⟩}

private def replacement : SubstituteDescendant := ⟨grandchild,common,.yes,.yes,.yes⟩
private def noReplacement : SubstituteDescendant := {replacement with wouldBeEntitledIfDepartingHadNotSurvivedOriginalDeath := .no}
private def deceasedDescendant : DescendantDeath :=
  ⟨exit,"Nachlass des anteilsberechtigten Kindes",.yes,.candidateList [replacement] .yes⟩
private def leavesNoSuccessor : DescendantDeath := {deceasedDescendant with candidates := .deathWithoutDescendantsEstablished}
private def onlyWidower : DescendantDeath := {leavesNoSuccessor with exit := noRemaining}
private def unknownEligibility : DescendantDeath := {deceasedDescendant with candidates := .unknown}
private def uncertainRemaining : DescendantDeath := {leavesNoSuccessor with exit := remainingUnknown}
private def withNonQualifyingChild : DescendantDeath := {deceasedDescendant with candidates := .candidateList [noReplacement] .yes}
private def conflictingBranch : DescendantDeath := {deceasedDescendant with candidates := .candidateList [replacement,noReplacement] .yes}

private def comparedFamily : IntestateSuccession.Family := {
  people := [⟨common,{atFall := .predeceased}⟩,⟨grandchild,{atFall := .living}⟩]
  legalRelationshipsReviewed := .yes
  descendants := ⟨[.line common .yes .yes [.line grandchild .yes .yes []]],.yes⟩
  parents := {noEligibleSecondOrder := .yes}
  grandparents := {noEligibleThirdOrder := .yes} }
private def hypothetical : IntestateSuccession.Facts := {
  context := ⟨"Konkret §1490","Ursprünglicher Todesfall mit fiktiv vorverstorbenem Stammvertreter",
    deceased,estate,410,640,.yes,.yes,.yes⟩
  family := comparedFamily
  spouseHistoryClosed := .yes}
private def withCounterfactual : DescendantDeath := {deceasedDescendant with
  candidates := .calculated hypothetical [{replacement with wouldBeEntitledIfDepartingHadNotSurvivedOriginalDeath := .unknown}] .yes .yes}

private def alreadyDeadAtLaterExit : DescendantDeath := {withCounterfactual with
  candidates := .calculated hypothetical [{replacement with legallyLeftBehindAtDepartingParticipantsDeath := .no}] .yes .yes}
private def personalEstateUnidentified : DescendantDeath := {deceasedDescendant with separateEstateOfThisDescendant := ""}

private def declaration : WaiverDeclaration := ⟨common,initialShare.share,estate,"Zuständiges Nachlassgericht","Erklärung K3",
  .known 550,.yes,.yes,.yes⟩
private def waiver : WaiverReview := ⟨exit,.declaration declaration,.own .yes,none⟩
private def lackingForm : WaiverReview := {waiver with route := .declaration {declaration with lawfullyPubliclyAuthenticated := .no}}
private def wrongCourt : WaiverReview := {waiver with route := .declaration {declaration with responsibleProbateCourtForThisEstate := .no}}
private def oldStamp : WaiverReview := {waiver with route := .declaration {declaration with delivered := .known 530}}
private def widowAlone : WaiverReview := {waiver with exit := noRemaining}
private def bothSignatures : WaiverContract := ⟨"Notarieller Vertrag Z6",initialShare.share,.known 550,.yes,.yes,
  [⟨survivor,"Notarieller Vertrag Z6",545,"Antrag U3",.yes⟩,⟨otherParticipant,"Notarieller Vertrag Z6",550,"Annahme S2",.yes⟩]⟩
private def byContract : WaiverReview := {waiver with route := .contract bothSignatures}
private def withheldAssent : WaiverReview := {waiver with route := .contract {bothSignatures with
  signatures := [⟨survivor,bothSignatures.id,545,"Antrag U3",.yes⟩,⟨otherParticipant,bothSignatures.id,550,"Annahme S2",.no⟩]}}
private def incompleteContractFile : WaiverReview := {byContract with exit.priorPositions.allRemainingLegallyIdentified := .unknown}
private def familyApproval : WaiverApproval := ⟨"Zuständiges Familiengericht","Akte F3",initialShare.share,common,
  declaration.declaration,.known 540,.yes,.yes,none⟩
private def parental : WaiverReview := {waiver with
  protection := .parentalCustody "Gesetzliche Vertreterin S1" .yes
  courtApproval := some familyApproval}
private def guardianship : WaiverReview := {parental with protection := .guardian "Vormund M7" .yes}
private def parentalApprovalUnclear : WaiverReview := {parental with courtApproval := none}
private def carer : WaiverReview := {waiver with
  route := .declaration {declaration with delivered := .known 530}
  protection := .carer "Betreuer M4" .yes
  courtApproval := some {familyApproval with authority := "Zuständiges Betreuungsgericht",legallyOperativeAt := .known 550}}
private def actualDateOpen : WaiverReview := {parentalApprovalUnclear with exit.triggered := {}}
private def anotherShareNotHeld : ContinuedInterest := {remainingShare with
  share := "Anderer Anteil X83"
  origin := .earlierReplacement "Anderer Anteil X83" (.known 470) .yes
  heldThisShareAtTime := .no}
private def mixedOpeningRoster : InterestRoster := ⟨[remainingShare,anotherShareNotHeld],.yes⟩
private def wrongApprovalDocument : WaiverReview := {parental with
  courtApproval := some {familyApproval with identifiedWaiverDocument := "Fremde Erklärung B5"}}

private def guarded (rows : List (Branch String)) (id : String) : Guard :=
  (rows.find? (fun b => b.id == id)).map (·.guard) |>.getD .bottom
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 54000
set_option maxHeartbeats 200000000

theorem deceased_descendants_share_stays_outside_their_estate_whatever_the_open_identity_of_the_successor :
    deceasedDescendant.preconditions.established ∧ unknownEligibility.preconditions.established ∧
    (guarded (deceasedDescendant.rules grandchild otherParticipant)
      "konkret-qualifizierter-abkoemmling-tritt-an-die-stelle").established ∧
    (guarded (withCounterfactual.rules grandchild otherParticipant)
      "konkret-qualifizierter-abkoemmling-tritt-an-die-stelle").established ∧
    (guarded (withNonQualifyingChild.rules grandchild otherParticipant)
      "konkret-qualifizierter-abkoemmling-tritt-an-die-stelle").established false ∧
    (guarded (alreadyDeadAtLaterExit.rules grandchild otherParticipant)
      "konkret-qualifizierter-abkoemmling-tritt-an-die-stelle").established false ∧
    openGuard personalEstateUnidentified.estateBound ∧
    (guarded (personalEstateUnidentified.rules grandchild otherParticipant)
      "konkret-qualifizierter-abkoemmling-tritt-an-die-stelle").established ∧
    openGuard (guarded (conflictingBranch.rules grandchild otherParticipant)
      "konkret-qualifizierter-abkoemmling-tritt-an-die-stelle") := by
  decide

theorem accretion_first_checks_the_represented_stem_then_other_participating_descendants :
    (exit.growsFromExit leavesNoSuccessor.preconditions leavesNoSuccessor.candidates otherParticipant).established ∧
    (exit.growsToSurvivor leavesNoSuccessor.preconditions leavesNoSuccessor.candidates).established false ∧
    (noRemaining.growsToSurvivor onlyWidower.preconditions onlyWidower.candidates).established ∧
    openGuard (remainingUnknown.growsToSurvivor uncertainRemaining.preconditions uncertainRemaining.candidates) ∧
    (exit.growsFromExit deceasedDescendant.preconditions deceasedDescendant.candidates otherParticipant).established false ∧
    (mixedOpeningRoster.forPerson continuing common 550 otherParticipant accretionSource).established := by
  decide

theorem unilateral_waiver_requires_exact_correct_form_legal_role_and_time :
    waiver.effective.established ∧ lackingForm.effective.established false ∧ wrongCourt.effective.established false ∧
    oldStamp.effective.established false ∧
    (waiver.notice survivor).guard.established ∧ (waiver.notice otherParticipant).guard.established ∧
    (waiver.notice common).guard.established false ∧ openGuard parentalApprovalUnclear.effective ∧
    (parentalApprovalUnclear.notice survivor).guard.established ∧ openGuard actualDateOpen.effective ∧
    (actualDateOpen.notice survivor).guard.established := by
  decide

theorem notarized_contract_needs_the_survivor_and_every_current_other_partner :
    byContract.byContract.established ∧ withheldAssent.byContract.established false ∧
    openGuard incompleteContractFile.byContract ∧
    ({byContract with route := .contract {bothSignatures with notarized := .no}}.byContract).established false := by
  decide

theorem court_authority_and_fictitious_exit_are_kept_separate_from_actual_descent_and_death :
    parental.effective.established ∧ guardianship.effective.established ∧ carer.effective.established ∧
    openGuard wrongApprovalDocument.effective ∧
    (guarded (waiver.effects otherParticipant) "nach-verzicht-waechst-anteil-dem-weiteren-anteilsberechtigten-abkoemmling-an").established ∧
    (guarded (widowAlone.effects otherParticipant)
      "nach-verzicht-waechst-anteil-ohne-weitere-anteilsberechtigte-dem-ueberlebenden-an").established ∧
    (deceasedDescendant.candidates.single exit grandchild).established := by
  decide

private def demo (id story : String) (branches : List (Branch String)) : PackageCase :=
  ⟨"FGN-" ++ id,story,branches,some fixture.death.assessedAt,[],[]⟩

def cases : List PackageCase := [
  demo "ANTEIL-DES-SELBST-VERSTORBENEN-NICHT-IM-EIGENEN-NACHLASS" "Das ursprünglich anteilsberechtigte gemeinsame Kind stirbt während der Fortsetzung. Die Frage nach den konkret nachrückenden Personen ist noch offen."
    (unknownEligibility.rules grandchild otherParticipant),
  demo "NACHRUECKEN-IM-STAMM" "Das rechtlich gemeinsame Enkelkind würde anstelle des ursprünglich anteilsberechtigten Kindes berufen, wenn dieses die zuerst verstorbene Ehefrau nicht überlebt hätte."
    (withCounterfactual.rules grandchild otherParticipant),
  demo "NACHRUECKEN-TROTZ-OFFENEM-EIGENEM-NACHLASS" "Der konkrete Anteil und der tatsächlich hinterlassene Abkömmling sind festgestellt. Die Bezeichnung des Nachlasses des später Verstorbenen ist für die Frage nach dessen Anteil noch offen."
    (personalEstateUnidentified.rules grandchild otherParticipant),
  demo "VERGLEICHSBERECHTIGTES-KIND-VOR-DEM-SPAETEREN-ERBFALL-VERSTORBEN" "In der Gegenrechnung am ersten Todesfall wäre das Enkelkind berufen. Beim späteren Tod des Stammvertreters gehörte es wegen eigenen früheren Todes nicht mehr zu den hinterlassenen Abkömmlingen."
    (alreadyDeadAtLaterExit.rules grandchild otherParticipant),
  demo "KIND-IST-NACH-KONKRETER-VERGLEICHSLAGE-NICHT-NACHRUECKBERECHTIGT" "Eine abstammende Person ist tatsächlich vorhanden, gehört aber nach der gesetzlich verlangten Vergleichslage nicht zum nachrückenden Kreis."
    (withNonQualifyingChild.rules grandchild otherParticipant),
  demo "KEIN-NACHRUECKEN-ANTEIL-WAECHST-ANDEREM-ABKOEMMLING-AN" "Der Verstorbene hinterließ keine nachrückenden Abkömmlinge. Ein anderer anteilsberechtigter Beteiligter hält weiter seinen konkreten Anteil."
    (leavesNoSuccessor.rules grandchild otherParticipant),
  demo "KEIN-WEITERER-ANTEILSBERECHTIGTER-ANTEIL-WAECHST-UEBERLEBENDEM-AN" "Neben dem verstorbenen Abkömmling gehörte nach nachgewiesenem Aktenstand keine weitere Person zur fortgesetzten Masse. Niemand rückt nach."
    (onlyWidower.rules grandchild otherParticipant),
  demo "WEITERE-ANTEILSBERECHTIGUNG-OFFEN" "Niemand rückt im Stamm des ausgeschiedenen Abkömmlings nach. Ob andere anteilsberechtigte Abkömmlinge noch beteiligt sind, ist offen."
    (uncertainRemaining.rules grandchild otherParticipant),
  demo "ERKLAERUNG-VERZICHTET-UND-GERICHT-SOLL-MITTEILEN" "Der anteilsberechtigte Abkömmling erklärt wirksam öffentlich beglaubigt beim zuständigen Nachlassgericht den Verzicht auf seinen Anteil. Überlebender und anderer anteilsberechtigter Abkömmling sind bekannt."
    (waiver.rules otherParticipant ++ [waiver.notice survivor,waiver.notice otherParticipant]),
  demo "NICHT-OEFFENTLICH-BEGLAUBIGTE-ERKLAERUNG" "Die konkrete Verzichtserklärung ist nachweislich nicht öffentlich beglaubigt."
    (lackingForm.rules otherParticipant),
  demo "VERTRAG-ALLE-GESETZLICH-ERFORDERLICHEN-BETEILIGTEN" "Ein zuvor notariell beurkundeter Antrag und die nachfolgende ebenfalls beurkundete Annahme binden beim Abschluss den Überlebenden und alle übrigen Anteilsberechtigten."
    (byContract.rules otherParticipant),
  demo "VERTRAG-BERECHTIGTER-VERWEIGERT-ZUSTIMMUNG" "Eine konkrete für den notariellen Vertrag erforderliche Partei lehnt die Vereinbarung ausdrücklich ab."
    (withheldAssent.rules otherParticipant),
  demo "VERTRAG-UEBRIGE-BETEILIGTE-UNVOLLSTAENDIG-GEPRUEFT" "Das notarielle Dokument und die vorhandenen Unterschriften sind geprüft. Die Erfassung der übrigen wirksam beteiligten Abkömmlinge bleibt unvollständig."
    (incompleteContractFile.rules otherParticipant),
  demo "VERZICHT-MIT-FAMILIENGERICHTLICHER-GENEHMIGUNG-BEI-SORGE" "Die konkret zur Erklärung berechtigte gesetzliche Vertreterin erhält die vorherige Genehmigung des zuständigen Familiengerichts."
    (parental.rules otherParticipant),
  demo "VORMUNDSCHAFT-FAMILIENGERICHT-GENEHMIGT" "Der für diesen Verzicht zuständige Vormund hat die entsprechende vorherige familiengerichtliche Genehmigung."
    (guardianship.rules otherParticipant),
  demo "VERZICHT-GENEHMIGUNG-OFFEN-MITTEILUNG-EIGENSTAENDIG" "Das Gericht hat die öffentlich beglaubigte Erklärung erhalten. Die erforderliche familiengerichtliche Genehmigung ist noch offen."
    (parentalApprovalUnclear.rules otherParticipant ++ [parentalApprovalUnclear.notice survivor]),
  demo "BETREUER-VERZICHT-WIRKT-AB-RECHTSKRAFT" "Die Betreuererklärung geht am Tag 530 beim zuständigen Gericht ein. Die dazu erteilte Genehmigung wird am Tag 550 rechtskräftig."
    (carer.rules otherParticipant),
  demo "VERZICHT-OHNE-WEITEREN-BERECHTIGTEN" "Das anteilsberechtigte gemeinsame Kind verzichtet wirksam. Nach vollständig erschlossener Akte bleibt außer dem überlebenden Ehegatten keine weitere berechtigte Person."
    (widowAlone.rules otherParticipant)]

def package : Package :=
  ⟨"continued-community-succession","Ausscheiden eines anteilsberechtigten Abkömmlings durch Tod oder Verzicht (§§ 1490–1491 BGB)",cases⟩

end GermanLegalLean.BGB.ContinuedCommunitySuccessionCases
