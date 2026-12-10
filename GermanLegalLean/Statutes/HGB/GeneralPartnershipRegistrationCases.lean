import GermanLegalLean.Statutes.HGB.GeneralPartnershipRegistration
import GermanLegalLean.Statutes.HGB.GeneralPartnershipCases
import GermanLegalLean.Statutes.HGB.CommercialRegisterFilingCases

namespace GermanLegalLean.HGB.GeneralPartnershipRegistration
namespace Examples

def base := GeneralPartnership.Examples.corporatePartner
def court := CommercialRegister.Examples.official.collection.keeper
def direct : Review := ⟨base,"Köln",court,.noPriorEntry⟩
def natural : PartnerDeclaration :=
  ⟨"Franz Linden",.naturalPerson "Linden" "Franz" "Bonn" .yes,.yes⟩
def entity : PartnerDeclaration :=
  ⟨"Kern Verwaltung GmbH",.entity "Kern Verwaltung GmbH" "GmbH" "Köln" .yes "AG Köln" "HRB 278",.yes⟩
def noBirth : PartnerDeclaration := { natural with details := .naturalPerson "Linden" "Franz" "Bonn" .no }
def noRegisterNumber : PartnerDeclaration := { entity with details := .entity "Kern Verwaltung GmbH" "GmbH" "Köln" .yes "AG Köln" "" }
def noRegisterRequired : PartnerDeclaration :=
  { entity with details := .entity "Kern Verwaltung GmbH" "GmbH" "Köln" .no "" "" }
def data : Contents :=
  ⟨base.business.business.id,base.firm,direct.seat,"Rue du Marché 1, Strasbourg",.yes,[natural,entity],.yes,.yes⟩
def applicants : Applicants := ⟨[natural.partnerId,entity.partnerId],.yes,.no⟩
def application : DirectApplication := ⟨data,CommercialRegisterFiling.Examples.standard,applicants⟩
def wrongCourt : Review := { direct with competentCourt := "Ein anderes Amtsgericht" }
def wrongFirm : Contents := { data with firm := "Eine andere OHG" }
def wrongSeat : Contents := { data with seat := "Bonn" }
def outsideEu : Contents := { data with address := "London", addressInEu := .no }
def missingPartner : Contents := { data with partners := [natural] }
def wrongNatural : Contents := { data with partners := [noBirth,entity] }
def wrongEntity : Contents := { data with partners := [natural,noRegisterNumber] }
def noRepresentation : Contents := { data with representationComplete := .no }
def noAssurance : Contents := { data with assuresNoPriorEntry := .no }
def prior : PriorEntry := ⟨.civilPartnership,"AG Bonn (GsR)","Kern und Linden eGbR","GsR 10",.yes⟩
def transferReview : Review := { direct with history := .previous prior }
def partnerRegister : Review :=
  { direct with history := .previous ⟨.professionalPartnership,"AG Bonn (PR)", "Kern und Linden PartG", "PR 55", .yes⟩ }
def statusData : Contents := { data with assuresNoPriorEntry := .no }
def status : StatusApplication :=
  ⟨statusData,applicants,prior.court,.occurred ⟨date("2026-03-01"),0⟩,.yes⟩
def noNotation : StatusTransfer :=
  ⟨status,.absent,.yes,.occurred ⟨date("2026-03-03"),0⟩,prior.court,court⟩
def transferred : StatusTransfer := { noNotation with notationEnteredAt := .occurred ⟨date("2026-03-02"),0⟩ }
def withoutReferral : StatusTransfer := { transferred with referredAt := .absent }
def earlyReferral : StatusTransfer := { transferred with referredAt := status.filedAt }
def badSource : StatusTransfer := { transferred with application := { status with submittedTo := court } }
def incompleteStatus : StatusTransfer := { transferred with application := { status with contents := wrongNatural } }
def externalStatus : StatusApplication := { status with submittedTo := "AG Bonn (PR)" }
def entry : EntryRecord :=
  ⟨data.companyId,court,"HRA 123",.occurred ⟨date("2026-03-04"),0⟩,prior.court,prior.name,prior.number⟩
def wrongFormerNumber : EntryRecord := { entry with formerNumber := "GsR 999" }
def sameDayEntry : EntryRecord := { entry with enteredAt := transferred.notationEnteredAt }
def sameDayTransfer : StatusTransfer := { transferred with referredAt := transferred.notationEnteredAt }
def entryNotice : EntryNotification :=
  ⟨court,prior.court,data.companyId,entry.number,⟨date("2026-03-04"),0⟩,.occurred ⟨date("2026-03-05"),0⟩⟩
def wrongEntryNotice : EntryNotification := { entryNotice with newNumber := "HRA 999" }
def refusal : Refusal := ⟨data.companyId,court,.occurred ⟨date("2026-03-09"),0⟩⟩
def notFinal : Refusal := { refusal with finalAt := .absent }
def refusalNotice : RefusalNotification :=
  ⟨court,prior.court,data.companyId,.occurred ⟨date("2026-03-10"),0⟩⟩
def wrongRejectionRecipient : RefusalNotification := { refusalNotice with toCourt := court }
def addressChange : Change := ⟨.address,"Straße A","Straße B",.yes,.occurred ⟨date("2026-05-01"),0⟩⟩
def firmChange : Change := { addressChange with kind := .firm, former := "Firma A", current := "Firma B" }
def seatChange : Change := { addressChange with kind := .seat, former := "Köln", current := "Bonn" }
def withdrawal : Change := { addressChange with kind := .withdrawal, former := "Frieda Kern", current := "" }
def accession : Change := { addressChange with kind := .accession, former := "", current := natural.partnerId }
def authorityChange : Change := { addressChange with kind := .representation, former := "allein", current := "gemeinsam" }
def unchanged : Change := { addressChange with current := addressChange.former }
def notDue : Change := { addressChange with effective := .occurred ⟨date("2027-01-01"),0⟩ }
def addressFiling : ChangeApplication := ⟨[addressChange],⟨[],.yes,.yes⟩,[],none⟩
def noCompanyFiling : ChangeApplication := { addressFiling with applicants := applicants }
def mixedFiling : ChangeApplication := { addressFiling with changes := [addressChange,firmChange], requiredPartners := applicants.signedForPartners }
def mixedAll : ChangeApplication := { mixedFiling with applicants := applicants }
def departing : DeathDeparture := ⟨withdrawal.former,.yes,.yes⟩
def deathFiling : ChangeApplication := ⟨[withdrawal],applicants,withdrawal.former :: applicants.signedForPartners,some departing⟩
def noDeathObstacle : ChangeApplication :=
  { deathFiling with death := some { departing with heirsHaveSpecialObstacle := .no } }
def misidentifiedDeath : ChangeApplication :=
  { deathFiling with death := some { departing with partnerId := natural.partnerId } }

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem direct_filing_needs_seat_court_and_complete_correct_data :
    (application.complete direct).established ∧ (application.atSeatCourt wrongCourt).established false ∧
    (wrongFirm.statesFirm direct).established false ∧ (wrongSeat.statesSeat direct).established false ∧
    (outsideEu.statesAddress direct).established false ∧ (noRepresentation.statesRepresentation direct).established false ∧
    (noAssurance.noEarlierEntryAssured direct).established false := by decide

theorem partner_identity_requirements_depend_on_legal_form :
    natural.naturalDetails.established ∧ noBirth.naturalDetails.established false ∧
    entity.entityDetails.established ∧ noRegisterNumber.entityDetails.established false ∧
    noRegisterRequired.entityDetails.established ∧ (missingPartner.identifiesPartners direct).established false ∧
    (wrongNatural.identifiesPartners direct).established false ∧ (wrongEntity.identifiesPartners direct).established false := by decide

theorem transfer_requires_source_application_notation_referral_and_data :
    (status.atSourceCourt transferReview).established ∧ (externalStatus.atSourceCourt partnerRegister).established ∧
    (application.atSeatCourt transferReview).established false ∧ (badSource.application.atSourceCourt transferReview).established false ∧
    (noNotation.notation transferReview).established false ∧ (withoutReferral.referral transferReview).established false ∧
    (earlyReferral.referral transferReview).established false ∧ (transferred.readyInOrdinaryCase transferReview).established ∧
    (incompleteStatus.readyInOrdinaryCase transferReview).established false := by decide

theorem analogous_procedure_depends_on_actual_dates_and_result :
    (transferred.conditionNotationComplies transferReview entry .yes).established ∧
    (transferred.conditionNotationComplies transferReview entry .no).established false ∧
    (sameDayTransfer.conditionNotationComplies transferReview sameDayEntry .no).established ∧
    (transferred.recordedSourceEntryDate transferReview entry entryNotice.reportedDate entryNotice.sent).established ∧
    (transferred.removeNotationRequired transferReview .absent (some refusal)).established ∧
    (transferred.removeNotationRequired transferReview .absent (some notFinal)).established false := by decide

theorem entry_and_refusal_notifications_preserve_origins_and_dates :
    (entry.originDetails transferred transferReview).established ∧
    (wrongFormerNumber.originDetails transferred transferReview).established false ∧
    (entryNotice.satisfies entry transferred transferReview).established ∧
    (wrongEntryNotice.satisfies entry transferred transferReview).established false ∧
    (refusalNotice.satisfies refusal transferred transferReview).established ∧
    (refusalNotice.satisfies notFinal transferred transferReview).established false ∧
    (wrongRejectionRecipient.satisfies refusal transferred transferReview).established false := by decide

theorem all_six_effective_registration_changes_are_reportable :
    (firmChange.mustReport direct).established ∧ (seatChange.mustReport direct).established ∧
    (addressChange.mustReport direct).established ∧ (withdrawal.mustReport direct).established ∧
    (accession.mustReport direct).established ∧ (authorityChange.mustReport direct).established ∧
    (unchanged.mustReport direct).established false ∧ (notDue.mustReport direct).established false := by decide

theorem company_address_filing_and_heir_exemption_have_distinct_requirements :
    (addressFiling.byRequiredParticipants direct).established ∧ (noCompanyFiling.byRequiredParticipants direct).established false ∧
    (mixedFiling.byRequiredParticipants direct).established false ∧ (mixedAll.byRequiredParticipants direct).established ∧
    (deathFiling.byRequiredParticipants direct).established ∧ (noDeathObstacle.byRequiredParticipants direct).established false ∧
    (misidentifiedDeath.byRequiredParticipants direct).established false := by decide

private def row (id details : String) (r : Review := direct) (a : DirectApplication := application)
    (s : StatusTransfer := transferred) (e : EntryRecord := entry) (n : EntryNotification := entryNotice)
    (f : Refusal := refusal) (change : ChangeApplication := addressFiling)
    (marker : Evidence := .yes) : BGB.PackageCase :=
  let check := r.company.assessment
  let changeDuty := Guard.any (change.changes.map (·.mustReport r))
  let transferApplicant := a.applicants.allRequired (r.company.partners.map GeneralPartnership.Partner.id)
  ⟨"hgb-general-partnership-registration-" ++ id,details,[
    check.finding venueSource [venueSource] "Die Erstanmeldung geht beim Gericht des Gesellschaftssitzes ein" (a.atSeatCourt r),
    check.finding firmSource [firmSource] "Die Anmeldung nennt die richtige Firma" (a.contents.statesFirm r),
    check.finding seatSource [seatSource] "Die Anmeldung nennt den richtigen Gesellschaftssitz" (a.contents.statesSeat r),
    check.finding addressSource [addressSource] "Die Anmeldung enthält eine Geschäftsanschrift in der Europäischen Union" (a.contents.statesAddress r),
    check.finding naturalPartnerSource [naturalPartnerSource] "Die Angaben zum bezeichneten natürlichen Gesellschafter sind vollständig"
      ((a.contents.partners.find? (·.partnerId == natural.partnerId)).map PartnerDeclaration.naturalDetails |>.getD .bottom),
    check.finding entityPartnerSource [entityPartnerSource] "Die Angaben zum bezeichneten rechtsfähigen Gesellschafter sind vollständig"
      ((a.contents.partners.find? (·.partnerId == entity.partnerId)).map PartnerDeclaration.entityDetails |>.getD .bottom),
    check.finding authoritySource [authoritySource] "Die Vertretungsbefugnisse sind angegeben" (a.contents.statesRepresentation r),
    check.finding assuranceSource [assuranceSource] "Das Fehlen der Voreintragung ist versichert" (a.contents.noEarlierEntryAssured r),
    check.finding sourceCourtSource [sourceCourtSource] "Der Statuswechsel wurde beim bisherigen Registergericht angemeldet" (s.application.atSourceCourt r),
    check.finding transferApplicationSource [transferApplicationSource] "Die Anmeldung des Statuswechsels liegt im Ausgangsregister vor" (s.application.atSourceCourt r),
    check.finding notationSource [notationSource] "Der Statuswechselvermerk wurde im bisherigen Register eingetragen" (s.notation r),
    check.finding transmissionSource [transmissionSource] "Das Verfahren wurde ordnungsgemäß an das Handelsregister abgegeben" (s.referral r),
    check.finding procedureSource [procedureSource] "Der zusätzliche Vermerk bei unterschiedlichen Eintragungstagen entspricht § 707c Abs. 2 BGB"
      (s.conditionNotationComplies r e marker),
    check.finding dataRemainSource [dataRemainSource] "Die regulären Eintragungsvoraussetzungen beim Statuswechsel liegen vor" (s.readyInOrdinaryCase r),
    check.finding originDetailsSource [originDetailsSource] "Die neue Eintragung enthält die früheren Registerdaten" (e.originDetails s r),
    check.finding entryNoticeSource [entryNoticeSource] "Die Mitteilung über Eintragungstag und neue Nummer wurde richtig abgegeben" (n.satisfies e s r),
    check.finding rejectionNoticeSource [rejectionNoticeSource] "Die rechtskräftige Ablehnung ist dem Ausgangsgericht mitzuteilen" (f.notificationDue s r),
    check.finding changesSource [changesSource] "Die wirksame Änderung ist zur Eintragung anzumelden" changeDuty,
    check.finding unanimousSource [unanimousSource] "Sämtliche Gesellschafter wirken bei der Erstanmeldung mit" transferApplicant,
    check.finding withoutHeirsSource [withoutHeirsSource] "Eine Mitwirkung der Erben darf entfallen" (change.exemptionForHeirs r),
    check.finding companyOnlySource [companyOnlySource] "Die Gesellschaft bewirkt die Anmeldung der bloßen Adressänderung"
      (change.byCompanyForAddressOnly r),
    check.finding "change-applicants" [changesSource,unanimousSource,withoutHeirsSource,companyOnlySource]
      "Die Anmeldeberechtigten haben an der Änderungsanmeldung mitgewirkt" (change.byRequiredParticipants r)],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "direct" "Sämtliche Gesellschafter melden die Gesellschaft vollständig und formgerecht beim zuständigen Gericht an.",
  row "wrong-court" "Die Anmeldung geht bei einem nicht zuständigen Registergericht ein." wrongCourt,
  row "wrong-firm" "Die Anmeldung enthält eine andere Firma." (a := { application with contents := wrongFirm }),
  row "wrong-seat" "Die Anmeldung enthält einen anderen Gesellschaftssitz." (a := { application with contents := wrongSeat }),
  row "outside-eu" "Die angemeldete Geschäftsanschrift liegt außerhalb der EU." (a := { application with contents := outsideEu }),
  row "birth-missing" "Beim natürlichen Gesellschafter fehlt das Geburtsdatum." (a := { application with contents := wrongNatural }),
  row "entity-number-missing" "Die vorgesehene Registernummer eines rechtsfähigen Gesellschafters fehlt." (a := { application with contents := wrongEntity }),
  row "representation-missing" "Die Vertretungsregelung ist unvollständig." (a := { application with contents := noRepresentation }),
  row "assurance-missing" "Die erforderliche Versicherung zur fehlenden Voreintragung fehlt." (a := { application with contents := noAssurance }),
  row "missing-applicant" "Nur einer der beiden erforderlichen Gesellschafter wirkt an der Erstanmeldung mit."
    (a := { application with applicants := ⟨[natural.partnerId],.yes,.no⟩ }),
  row "status-transfer" "Die Gesellschaft wechselt nach vollständiger Anmeldung, Vermerk und Abgabe in das Handelsregister." transferReview,
  row "wrong-source-court" "Die bestehende Gesellschaft reicht die Anmeldung direkt beim Handelsregistergericht ein." transferReview (s := badSource),
  row "no-notation" "Der erforderliche Statuswechselvermerk fehlt." transferReview (s := noNotation),
  row "no-referral" "Das bisherige Registergericht hat das Verfahren noch nicht abgegeben." transferReview (s := withoutReferral),
  row "documents-incomplete" "Die Gesellschafterangaben bleiben beim Statuswechsel unvollständig." transferReview (s := incompleteStatus),
  row "no-conditional-notation" "Die Registereintragungen erfolgen an verschiedenen Tagen. Der Wirksamkeitsvermerk fehlt."
    transferReview (marker := .no),
  row "different-old-number" "Die neue Eintragung gibt eine andere Nummer der bisherigen Eintragung an." transferReview (e := wrongFormerNumber),
  row "different-new-number-in-notice" "Die Mitteilung an das abgebende Gericht nennt eine falsche neue Registernummer."
    transferReview (n := wrongEntryNotice),
  row "refusal-not-final" "Die Ablehnung der Eintragung ist noch nicht rechtskräftig." transferReview (f := notFinal),
  row "address-only" "Die Gesellschaft meldet ausschließlich die geänderte Geschäftsanschrift an.",
  row "address-filed-by-partners-only" "Die Gesellschafter wirken mit. Eine Anmeldung für die Gesellschaft ist nicht belegt." (change := noCompanyFiling),
  row "address-and-firm" "Mit der Anschrift wird die geänderte Firma angemeldet. Die Beteiligung aller Gesellschafter fehlt." (change := mixedFiling),
  row "no-change" "Die verlangte Änderung ist noch nicht wirksam." (change := { addressFiling with changes := [notDue] }),
  row "heirs-exempt" "Besondere Hindernisse stehen einer Mitwirkung der Erben des ausgeschiedenen Gesellschafters entgegen." (change := deathFiling),
  row "heirs-required" "Besondere Hindernisse für die Mitwirkung der Erben liegen nicht vor." (change := noDeathObstacle)
]

end Examples

def package : BGB.Package :=
  ⟨"general-partnership-registration","Erstanmeldung, Statuswechsel und Änderungen einer OHG nach § 106 HGB",Examples.cases⟩

end GermanLegalLean.HGB.GeneralPartnershipRegistration
