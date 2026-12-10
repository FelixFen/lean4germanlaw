import GermanLegalLean.Statutes.BGB.CommunityJointIndividualPowers

namespace GermanLegalLean.BGB.CommunityJointIndividualPowersCases

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunityJointManagement CommunityJointIndividualPowers
open CommunitySpousesIndividualRights (PersonalMatter)
open MarriageImpediments (Key)

private def spouses : Key := ⟨"Ehe JE42","Anna Klein","Karlo Seifert"⟩
private def couple : Couple := ⟨spouses,170,680,.yes,.yes,.no⟩
private def contract : MarriageContracts.Contract :=
  ⟨spouses,"Ehevertrag F29",.known 170,680,.existing couple,.yes,.yes⟩
private def terms : Terms := ⟨contract.id,"Gütergemeinschaft H2",.yes,[.chooseCommunity],.yes⟩
private def record : JointRecording := ⟨contract.id,"Termin G2","Notar L51","U11",
  ⟨spouses.first,spouses.first,"Termin G2",.known 170,.yes⟩,⟨spouses.second,spouses.second,"Termin G2",.known 170,.yes⟩,.yes⟩
private def participates (person : String) : SpouseParticipation :=
  ⟨person,person,.personally,⟨some 37,.no,.no,.no,.no,.no⟩,.noneApplicable .yes⟩
private def agreement : OperativeAgreement := ⟨contract,terms,.jointNotarial record,participates spouses.first,participates spouses.second,
  .noRestrictiveReferrals .yes,.known 205,.yes,.yes,.yes⟩
private def jointAt (date : Tick) : JointManagement := ⟨⟨agreement,date,.yes⟩,.joint "Gemeinsame Verwaltung V26" .yes⟩
private def management := jointAt 400

private def emergency : EmergencyParticipation :=
  ⟨management,spouses.first,spouses.second,.transaction "Unaufschiebbarer Auftrag zur Sicherung S32",.illness,.yes,.yes,.yes⟩
private def emergencySuit : EmergencyParticipation :=
  {emergency with business := .lawsuit "Eilrechtsschutz zum Gesamtgut G14",prevention := .absence}

private def pursue (id : String) (subject : IndividualAffair) : IndividualReview := ⟨management,spouses.first,id,subject,.yes⟩
private def own (id : String) : PersonalMatter := ⟨id,spouses.first,.known 300,.yes⟩
private def another (id : String) : PersonalMatter := ⟨id,spouses.second,.known 300,.yes⟩
private def ownInheritance := pursue "Annahme E1" (.succession .inheritance .acceptance (own "Erbschaft J34"))
private def ownLegacy := pursue "Ausschlagung X4" (.succession .legacy .renunciation (own "Vermächtnis H5"))
private def ownCompulsory := pursue "Verzicht T9" (.waiveCompulsoryShare (own "Pflichtteilsposition G11"))
private def ownGain := pursue "Verzicht G14" (.waiveAccruedGains (own "Zugewinn R3"))
private def ownInventory := pursue "Eigenes Inventar I4" (.ownInventory (own "Eigene Erbschaft J34"))
private def otherEstate := another "Andere Erbschaft F9"
private def otherInventory := pursue "Inventar I5" (.otherInventory otherEstate (.notPrivate .yes))
private def specialEstate : Classification := ⟨management.community,
  ⟨spouses,contract.id,"Rechtsposition T91",spouses.second,"Nicht übertragbare erlangte Rechtsposition",
    .later (.known 300) .yes,.yes,.no,.yes⟩,[],.yes⟩
private def otherPrivateInventory :=
  pursue "Inventar I5" (.otherInventory otherEstate (.assigned otherEstate.id specialEstate .yes))
private def otherPendingInventory := pursue "Inventar I5" (.otherInventory otherEstate .unknown)
private def rejectOffer := pursue "Ablehnung K15" (.rejectOffer (own "Vertragsangebot F22"))
private def rejectGift := pursue "Ablehnung K16" (.rejectGift (own "Schenkungsangebot M55"))

private def right : Classification := ⟨management.community,
  ⟨spouses,contract.id,"Gesamtgutsrecht N48",spouses.first,"Gemeinsam gehaltenes Recht",.initial .yes,.yes,.yes,.yes⟩,[],.yes⟩
private def transact := pursue "Geschäft P32" (.transactWithOther spouses.second .yes)
private def rightAgainstSpouse : ClaimedJointRight := ⟨right,spouses.second,"Gerichtliche Geltendmachung R27",.yes⟩
private def sueOther := pursue "Geltendmachung R27" (.sueOther rightAgainstSpouse)
private def proceeding : ContinuedSuit := ⟨"Rechtsstreit X17",spouses.first,.known 198,.yes,.unknown⟩
private def continueSuit := pursue "Fortsetzung V4" (.continueSuit proceeding)
private def rightAgainstThird : ClaimedJointRight :=
  {rightAgainstSpouse with defendant := "Dritte Person D61",judicialAction := "Gerichtliche Geltendmachung B1"}
private def disposition : UnapprovedDisposition := ⟨jointAt 370,"Verfügung D9",right.asset.id,spouses.second,spouses.first,
  .known 370,.yes,.yes,.yes⟩
private def sueThird := pursue "Geltendmachung B1" (.sueThird rightAgainstThird disposition)
private def oppose := pursue "Widerspruch T10" (.opposeEnforcement "Vollstreckung W17" .yes .yes)
private def conserve := pursue "Sicherung S55" (.conserve "Erforderliche Sicherung des Gesamtgutsgegenstands" .yes .yes)

private def row (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun finding => finding.id == id && finding.supported)
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 34000
set_option maxHeartbeats 50000000

theorem emergency_authority_requires_prevention_and_danger_but_allows_both_forms_of_name :
    emergency.allowed.established ∧ emergencySuit.allowed.established ∧
    row emergency.rules "alleinige-notverwaltung-im-eigenen-namen" ∧
    row emergencySuit.rules "alleinige-notverwaltung-im-namen-beider-ehegatten" ∧
    ({emergency with prevention := .neither}.allowed).established false ∧
    ({emergency with impedimentCausedInabilityToParticipate := .no}.allowed).established false ∧
    openGuard ({emergency with delayCreatesDanger := .unknown}.allowed) := by decide

theorem personal_decisions_require_own_legal_position_and_keep_other_estate_inventory_distinct :
    ownInheritance.allowed.established ∧ ownLegacy.allowed.established ∧ ownCompulsory.allowed.established ∧
    ownGain.allowed.established ∧ rejectOffer.allowed.established ∧ rejectGift.allowed.established ∧
    ({ownInheritance with actor := spouses.second}.allowed).established false ∧
    ownInventory.allowed.established ∧ otherInventory.allowed.established ∧ otherPrivateInventory.allowed.established false ∧
    row otherPrivateInventory.rules "privater-nachlass-des-anderen-von-inventarbefugnis-ausgenommen" ∧
    openGuard otherPendingInventory.allowed := by decide

theorem spouse_directed_acts_pool_litigation_and_continuation_have_separate_domains :
    transact.allowed.established ∧ sueOther.allowed.established ∧ continueSuit.allowed.established ∧
    ({transact with affair := .transactWithOther spouses.first .yes}.allowed).established false ∧
    ({sueOther with affair := .sueOther rightAgainstThird}.allowed).established false ∧
    ({continueSuit with affair := .continueSuit {proceeding with pending := .known 210}}.allowed).established false ∧
    openGuard ({continueSuit with affair := .continueSuit {proceeding with pending := .known 205}}.allowed) := by decide

theorem third_party_litigation_requires_linked_unauthorized_disposition_and_absence_of_approval :
    sueThird.allowed.established ∧
    ({sueThird with affair := .sueThird rightAgainstThird {disposition with requiredPriorConsentWasAbsent := .no}}.allowed).established false ∧
    ({sueThird with affair := .sueThird rightAgainstThird {disposition with noEffectiveApprovalThroughReview := .no}}.allowed).established false ∧
    openGuard ({sueThird with affair := .sueThird rightAgainstThird {disposition with requiredPriorConsentWasAbsent := .unknown}}.allowed) ∧
    ({sueThird with affair := .sueThird rightAgainstSpouse disposition}.allowed).established false := by decide

theorem enforcement_and_urgent_conservation_rely_on_their_own_prerequisites :
    oppose.allowed.established ∧ conserve.allowed.established ∧
    openGuard ({oppose with affair := .opposeEnforcement "Vollstreckung W17" .yes .unknown}.allowed) ∧
    ({oppose with affair := .opposeEnforcement "Vollstreckung W17" .no .yes}.allowed).established false ∧
    ({conserve with affair := .conserve "Erforderliche Sicherung" .yes .no}.allowed).established false ∧
    ({conserve with affair := .conserve "Eilmaßnahme ohne Erhaltungszweck" .no .yes}.allowed).established false ∧
    ({emergency with prevention := .neither}.allowed).established false := by decide

private def demo (id description : String) (rules : List (Branch String)) : PackageCase :=
  ⟨"EV-" ++ id,description,rules,some contract.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "NOTVERWALTUNG-ZUM-RECHTSGESCHAEFT" "Einer der Ehegatten ist krankheitsbedingt an der Mitwirkung am notwendigen Geschäft gehindert. Aufschub gefährdet das Gesamtgut."
    emergency.rules,
  demo "NOTVERWALTUNG-ZUM-RECHTSSTREIT" "Der Ehegatte ist durch Abwesenheit an der Mitwirkung am bezeichneten eiligen Rechtsstreit gehindert."
    emergencySuit.rules,
  demo "NOTVERWALTUNG-BEI-OFFENER-GEFAHR" "Die krankheitsbedingte Verhinderung ist belegt. Ob mit Aufschub Gefahr verbunden ist, bleibt offen."
    ({emergency with delayCreatesDanger := .unknown}.rules),
  demo "ANNAHME-DER-EIGENEN-ERBSCHAFT" "Einer der Ehegatten will die ihm angefallene Erbschaft allein annehmen."
    ownInheritance.rules,
  demo "AUSSCHLAGUNG-DES-EIGENEN-VERMAECHTNISSES" "Einer der Ehegatten will das ihm angefallene Vermächtnis allein ausschlagen."
    ownLegacy.rules,
  demo "VERZICHT-AUF-EIGENEN-PFLICHTTEIL" "Der Pflichtteil ist dem handelnden Ehegatten zugeordnet."
    ownCompulsory.rules,
  demo "VERZICHT-AUF-EIGENEN-ZUGEWINNAUSGLEICH" "Der Zugewinnausgleich ist rechtlich dem handelnden Ehegatten zugeordnet."
    ownGain.rules,
  demo "INVENTAR-EIGENE-ERBSCHAFT" "Die Erbschaft ist dem Ehegatten selbst angefallen."
    ownInventory.rules,
  demo "INVENTAR-ERBSCHAFT-DES-ANDEREN" "Die Erbschaft ist dem anderen Ehegatten angefallen. Ihre Zuordnung zu dessen Vorbehaltsgut oder Sondergut wurde geprüft und ausgeschlossen."
    otherInventory.rules,
  demo "INVENTAR-PRIVATER-NACHLASS-DES-ANDEREN" "Die dem anderen Ehegatten angefallene Erbschaft gehört im geprüften Fall zu dessen Sondergut."
    otherPrivateInventory.rules,
  demo "INVENTAR-VERMOEGENSZUORDNUNG-OFFEN" "Das Inventar betrifft die Erbschaft des anderen Ehegatten. Ihre güterrechtliche Zuordnung ist ungeklärt."
    otherPendingInventory.rules,
  demo "ANGEBOT-ABLEHNEN" "Das Vertragsangebot wurde dem handelnden Ehegatten selbst gemacht."
    rejectOffer.rules,
  demo "SCHENKUNG-ABLEHNEN" "Die Schenkung ist dem handelnden Ehegatten selbst angeboten worden."
    rejectGift.rules,
  demo "GESAMTGUTSGESCHAEFT-GEGENUEBER-EHEGATTEN" "Das konkrete auf das Gesamtgut bezogene Rechtsgeschäft soll gegenüber dem anderen Ehegatten vorgenommen werden."
    transact.rules,
  demo "GESAMTGUTSRECHT-GERICHTLICH-GEGEN-EHEGATTEN" "Das Recht gehört zum Gesamtgut. Es soll gegen den anderen Ehegatten gerichtlich geltend gemacht werden."
    sueOther.rules,
  demo "FORTSETZUNG-BEI-ANFAENGLICHER-ANHAENGIGKEIT" "Derselbe Rechtsstreit war beim Eintritt in die Gütergemeinschaft bereits anhängig."
    continueSuit.rules,
  demo "RECHTSSTREIT-ERST-NACH-EINTRITT-ANHAENGIG" "Die rechtliche Anhängigkeit des konkret bezeichneten Rechtsstreits begann erst nach Eintritt in die Gütergemeinschaft."
    ({continueSuit with affair := .continueSuit {proceeding with pending := .known 210}}.rules),
  demo "GESAMTGUTSRECHT-NACH-VERFUEGUNG-GEGEN-DRITTEN" "Der andere Ehegatte hat ohne die notwendige Zustimmung über genau dieses Gesamtgutsrecht verfügt. Der Ehegatte will es gegen einen Dritten gerichtlich geltend machen."
    sueThird.rules,
  demo "VERFUEGUNG-NACH-ERTEILTER-ZUSTIMMUNG" "Die nach der Fallprüfung erforderliche Zustimmung fehlte nicht. Der konkrete Schutzweg nach § 1455 Nr. 8 wird geprüft."
    ({sueThird with affair := .sueThird rightAgainstThird {disposition with requiredPriorConsentWasAbsent := .no}}.rules),
  demo "WIDERSPRUCH-IN-DER-ZWANGSVOLLSTRECKUNG" "Der nach der Verfahrensprüfung bestehende Widerspruch richtet sich gegen die bestimmte Vollstreckung in das Gesamtgut."
    oppose.rules,
  demo "WIDERSPRUCHSRECHT-OFFEN" "Die Vollstreckung betrifft das Gesamtgut. Das konkret gerichtliche Widerspruchsrecht ist noch ungeklärt."
    ({oppose with affair := .opposeEnforcement "Vollstreckung W17" .yes .unknown}.rules),
  demo "DRINGLICHE-ERHALTUNGSMASSNAHME" "Die bezeichnete Maßnahme ist zur Erhaltung des Gesamtguts notwendig und kann wegen Gefahr nicht aufgeschoben werden."
    conserve.rules,
  demo "ERHALTUNGSMASSNAHME-OHNE-AUFSCHUBGEFAHR" "Die Maßnahme ist zum Erhalt erforderlich. Ein Aufschub verursacht nach der Fallprüfung keine Gefahr."
    ({conserve with affair := .conserve "Erforderliche Sicherung" .yes .no}.rules)]

def package : Package :=
  ⟨"community-joint-individual-powers","Notverwaltung und Einzelbefugnisse bei gemeinschaftlicher Verwaltung (§§ 1454–1455 BGB)",cases⟩

end GermanLegalLean.BGB.CommunityJointIndividualPowersCases
