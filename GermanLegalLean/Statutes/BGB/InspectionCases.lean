import GermanLegalLean.Statutes.BGB.InspectionPresentation

namespace GermanLegalLean.BGB.InspectionCases

open InspectionRights InspectionPresentation

private def event (name : String) (time : Tick) : PerformanceBreach.Occurrence := ⟨name,time,.yes⟩
private def asOf : Tick := 90
private def key : InspectionKey := ⟨"Rahmen G925","Mina","Aaron","Rahmennummer G925 feststellen"⟩
private def documentKey : InspectionKey := ⟨"Urkunde R11","Mina","Liska","Vertragsinhalt R11 einsehen"⟩
private def claim : ClaimInRespectOfThing := ⟨key,"Herausgabe des Rahmens G925"⟩
private def thing : ThingReview := ⟨⟨key,asOf,.yes,.yes⟩,.yes,[.existingClaim claim .yes .yes],.yes⟩
private def clarification := {thing with grounds := [.toVerifyClaim claim .yes .yes]}
private def unrelated := {thing with grounds := [.existingClaim claim .yes .no]}
private def interest : DocumentGround := .preparedInApplicantsInterest documentKey .yes
private def relationship : DocumentGround :=
  .recordsLegalRelationship documentKey "Selin" "Vertrag R11 zwischen Mina und Selin" .yes
private def talks (participants : NegotiationPair) : DocumentGround :=
  .containsNegotiations documentKey "Verhandlung über Vertrag R11" participants .yes
private def direct := talks (.direct "Selin")
private def throughFirst := talks (.withCommonIntermediary "Selin" "Mina" "Kian" .yes)
private def throughSecond := talks (.withCommonIntermediary "Selin" "Selin" "Kian" .yes)
private def unsuitableMediator := talks (.withCommonIntermediary "Selin" "Selin" "Kian" .no)
private def access (grounds : List DocumentGround) : DocumentReview :=
  ⟨⟨documentKey,asOf,.yes,.yes⟩,.yes,.yes,grounds,.yes⟩
private def demand : PresentationRequest := ⟨.thing thing,event "Vorlegung des Rahmens G925 verlangt" 20,.yes⟩
private def origin : Location := ⟨key,"Darmstadt",asOf,.yes⟩
private def alternateByHolder : ChangeOfLocation :=
  ⟨demand.key,event "Anderer Ort durch Besitzer beantragt" 24,key.possessor,"Hanau",.yes⟩
private def alternateByApplicant : ChangeOfLocation :=
  ⟨demand.key,event "Anderer Ort durch Antragstellerin beantragt" 25,key.applicant,"Mainz",.yes⟩
private def ordinary : PlaceReview := ⟨origin,[],.yes⟩
private def oneAlternative : PlaceReview := ⟨origin,[alternateByHolder],.yes⟩
private def twoAlternatives : PlaceReview := ⟨origin,[alternateByHolder,alternateByApplicant],.yes⟩
private def names (places : PlaceReview) : List String :=
  ((places.findings demand asOf).filter (·.supported)).map (·.outcome)
private def credit (cents : Nat) : CostAdvance :=
  .credited key.applicant key.possessor (event "Vorschuss wurde gutgeschrieben" 39) cents .yes .yes
private def deferredAdvance : CostAdvance :=
  .credited key.applicant key.possessor (event "Spätere Gutschrift" 95) 4000 .yes .unknown
private def safeguarded : Security := .provided key.possessor (event "Sicherheit geleistet" 41) .yes .yes
private def laterSecurity : Security := .provided key.possessor (event "Spätere Sicherheit" 96) .yes .unknown
private def missingSecurity : Security := .missing .yes
private def expense : CostAndSecurityReview := ⟨demand.key,.found 4000,credit 4000,safeguarded⟩
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

theorem a_concrete_claim_or_the_purpose_of_verifying_it_requires_its_own_interest :
    (thing.mayRequireInspection asOf).established ∧
    (clarification.mayRequireInspection asOf).established ∧
    (unrelated.mayRequireInspection asOf).established false ∧
    openGuard ({clarification with grounds := [.unknown]}.mayRequireInspection asOf) ∧
    openGuard (({thing with grounds := [.existingClaim {claim with key.possessor := "Fremder Besitzer"} .yes .yes]}).mayRequireInspection
      asOf) ∧
    ({thing with grounds := [.existingClaim claim .no .yes,.toVerifyClaim claim .yes .yes]}.mayRequireInspection asOf).established ∧
    openGuard (({thing with grounds := [.existingClaim claim .no .yes],otherGroundsFullyExamined := .unknown}).mayRequireInspection
      asOf) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem the_instrument_requires_actual_possession_legal_interest_and_one_legally_scoped_ground :
    ((access [interest]).mayRequireAccess asOf).established ∧
    ((access [relationship]).mayRequireAccess asOf).established ∧
    ((access [direct]).mayRequireAccess asOf).established ∧
    ((access [throughFirst]).mayRequireAccess asOf).established ∧
    ((access [throughSecond]).mayRequireAccess asOf).established ∧
    ((access [unsuitableMediator]).mayRequireAccess asOf).established false ∧
    ((access [unsuitableMediator,relationship]).mayRequireAccess asOf).established ∧
    ({access [interest] with applicantHasLegalInterestInInspection := .no}.mayRequireAccess asOf).established false ∧
    openGuard ({access [] with completeDocumentBasisExamined := .unknown}.mayRequireAccess asOf) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem the_actual_location_is_the_default_and_both_scoped_alternatives_can_be_effective :
    names ordinary = ["Darmstadt"] ∧
    names oneAlternative = ["Hanau"] ∧
    names twoAlternatives = ["Hanau","Mainz"] ∧
    twoAlternatives.unresolvedPlaces demand asOf ∧
    names {oneAlternative with requests := [{alternateByHolder with goodCauseForThisDifferentPlace := .no}]} = ["Darmstadt"] ∧
    names {ordinary with relevantLocationRequestsFullyExamined := .unknown} = [] ∧
    (demand.bearsCostsAndRisk asOf).established := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem the_possessor_can_refuse_for_either_real_deficit_and_both_requirements_can_be_met :
    (expense.possessorMayRefuse demand asOf).established false ∧
    ({expense with advance := credit 3500}.possessorMayRefuse demand asOf).established ∧
    ({expense with security := missingSecurity}.possessorMayRefuse demand asOf).established ∧
    openGuard ({expense with security := .unknown}.possessorMayRefuse demand asOf) ∧
    (({expense with costsToAdvance := .found 0,advance := .unknown,security := .notRequired .yes}).possessorMayRefuse
      demand asOf).established false ∧
    openGuard ({expense with advance := deferredAdvance}.possessorMayRefuse demand asOf) ∧
    openGuard ({expense with security := laterSecurity}.possessorMayRefuse demand asOf) ∧
    openGuard ({expense with advance := credit 3500}.possessorMayRefuse {demand with request.atTime := 21} asOf) ∧
    (thing.mayRequireInspection asOf).established := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private def casePrefix := "inspection-"
private def reportFinding (id source subject statement : String) (guard : Guard) : Branch String :=
  ⟨casePrefix ++ id,[source],subject,statement,guard,none⟩

private def thingCase (id story : String) (review : ThingReview := thing) : PackageCase :=
  ⟨casePrefix ++ id,story,[
    reportFinding "thing-right" inspectionSource review.scope.key.subject
      "Die Person kann vom Besitzer Vorlegung zur Besichtigung oder Gestattung der Besichtigung verlangen."
      (review.mayRequireInspection asOf)
  ],some asOf,[],[]⟩

private def documentCase (id story : String) (review : DocumentReview) : PackageCase :=
  let subject := review.scope.key.subject
  let annotated := [(applicantInterestSource,"own-interest","Die Person kann Einsicht in die in ihrem Interesse errichtete Urkunde verlangen."),
    (legalRelationshipSource,"relationship","Die Person kann Einsicht in die Urkunde über ihr Rechtsverhältnis verlangen."),
    (negotiationSource,"talks","Die Person kann Einsicht in die Urkunde mit den bezeichneten Verhandlungen verlangen.")]
  let details := annotated.map fun (source,tag,text) =>
    let checked := (review.grounds.map (·.evaluate review.scope.key)).filter (fun item => item.1 == source)
    let rest := SuretyAgreement.fact source "Ein weiterer Anknüpfungstatbestand derselben Kategorie ist bestätigt"
      (match review.completeDocumentBasisExamined with
        | .yes => .no
        | .disputed => .disputed
        | _ => .unknown)
    reportFinding tag source subject text (.all [review.qualifies asOf source,.any (rest :: checked.map Prod.snd)])
  ⟨casePrefix ++ id,story,details,some asOf,[],[]⟩

private def deliveryCase (id story : String) (places : PlaceReview := ordinary) (costs : CostAndSecurityReview := expense) :
    PackageCase :=
  let whereTo := (places.findings demand asOf).map (fun finding => finding.map (fun place => "Der Vorlegungsort ist " ++ place ++ "."))
  ⟨casePrefix ++ id,story,whereTo ++ [
    reportFinding "expense-bearer" burdenSource key.subject
      s!"Die Person, die die Vorlegung verlangt, trägt Gefahr und Kosten. Hier ist das {key.applicant}."
      (demand.bearsCostsAndRisk asOf),
    reportFinding "right-to-refuse" refusalSource key.subject
      "Der Besitzer kann die Vorlegung bis zum vollständigen Vorschuss und zur ausreichenden Sicherheitsleistung verweigern."
      (costs.possessorMayRefuse demand asOf)
  ],some asOf,[],if places.unresolvedPlaces demand asOf then ["Zwei unterschiedlich belegte Vorlegungsorte stehen zur Prüfung."] else []⟩

def package : Package := ⟨"inspection-and-production","Besichtigung, Urkundeneinsicht und Vorlegung nach §§ 809–811 BGB",[
  thingCase "existing-claim" "Mina benötigt die Rahmennummer für ihren Anspruch gegen den Besitzer.",
  thingCase "claim-clarification" "Mina möchte mit der Rahmennummer klären, ob sie einen Anspruch gegen den Besitzer hat." clarification,
  thingCase "unrelated-inspection" "Die Besichtigung hat keinen Bezug zur belegten Rechtsfrage." unrelated,
  documentCase "interested-in-production" "Die Urkunde wurde im Interesse Minas errichtet." (access [interest]),
  documentCase "relationship-documented" "Die Urkunde belegt das Vertragsverhältnis zwischen Mina und Selin." (access [relationship]),
  documentCase "direct-negotiation" "Mina und Selin verhandelten selbst. Ihre Verhandlungen stehen in der Urkunde." (access [direct]),
  documentCase "common-intermediary" "Selin verhandelte mit dem gemeinschaftlichen Vermittler Kian. Die Urkunde enthält diese Verhandlungen." (access [throughSecond]),
  documentCase "unrelated-intermediary" "Kian trat allein für Selin auf. Die Akte schließt eine gemeinschaftliche Vermittlung aus." (access [unsuitableMediator]),
  documentCase "legal-interest-open" "Mina möchte Einsicht. Ihr rechtliches Interesse ist bisher ungeklärt."
    {access [interest] with applicantHasLegalInterestInInspection := .unknown},
  deliveryCase "ordinary-location" "Die Sache liegt in Darmstadt. Bis zum Stichtag hat keine Partei einen anderen Ort verlangt.",
  deliveryCase "other-place-holder" "Der Besitzer verlangt Hanau. Sein wichtiger Grund ist festgestellt. Mina bleibt die Person, die die Vorlegung verlangt." oneAlternative,
  deliveryCase "rejected-other-place" "Der Besitzer wünscht Hanau. Einen wichtigen Grund hat die Prüfung ausgeschlossen."
    {oneAlternative with requests := [{alternateByHolder with goodCauseForThisDifferentPlace := .no}]},
  deliveryCase "two-locations" "Für Hanau und Mainz machen die Beteiligten belegte wichtige Gründe geltend." twoAlternatives,
  deliveryCase "short-advance" "Von 4.000 Cent Kosten sind 3.500 Cent vorgeschossen. Die erforderliche Sicherheit ist bereits gestellt."
    ordinary {expense with advance := credit 3500},
  deliveryCase "missing-security" "Der Kostenvorschuss ist vollständig. Die erforderliche Sicherheit fehlt."
    ordinary {expense with security := missingSecurity},
  deliveryCase "security-open" "Der Kostenvorschuss ist vollständig. Ob die Sicherheit geleistet wurde, steht noch nicht fest."
    ordinary {expense with security := .unknown},
  deliveryCase "later-single-advance" "Ein Vorschuss ist erst für einen späteren Zeitpunkt belegt. Die Akte zum Stichtag ist unvollständig."
    ordinary {expense with advance := deferredAdvance},
  deliveryCase "later-single-security" "Ein Beleg deckt eine Sicherheit erst nach dem Stichtag ab. Der frühere Stand bleibt offen."
    ordinary {expense with security := laterSecurity}
]⟩

end GermanLegalLean.BGB.InspectionCases
