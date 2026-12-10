import GermanLegalLean.Statutes.BGB.AnnuityPromiseForm

namespace GermanLegalLean.BGB.AnnuityPromiseFormCases

open AnnuityPromiseForm
open AnnuityPeriods (AnnuityKey)
open PerformanceBreach (Occurrence)
open AvoidanceGrounds (Moment)
open Std.Time (PlainDate)

namespace Fixtures

def event (label : String) (when : Tick) : Occurrence := ⟨label,when,.yes⟩
def isOpen (g : Guard) : Bool := !g.established && !g.established false
def payer := "Sven Riedel"
def creditor := "Nila Ott"
def entitlement : AnnuityKey := ⟨"Leibrente Rentenvereinbarung 19",payer,creditor⟩

def row (tag id explanation : String) (asOf : Tick) (findings : List (Branch String)) : PackageCase :=
  ⟨tag ++ "-" ++ id,explanation,findings,some asOf,(findings.flatMap (·.guard.premises)).eraseDups,
    ["Die Rechtsgrundlage, konkreten Vertragsteile und Zeitpunkte sind in der synthetischen Fallakte einzeln zugeordnet."]⟩

end Fixtures

open Fixtures

def contractKey : PromiseKey := ⟨entitlement,"Vertrag R19","Versprechensurkunde R19-D","Rentenanteil R19-A"⟩

def contract : Promise :=
  ⟨contractKey,event "Sven gibt das konkrete Rentenversprechen ab" 40,event contractKey.contract 45,170,.yes,.yes,.unknown,.yes⟩

def ordinaryPurpose (p : Promise) (f : Evidence := .no) : MaintenancePurpose :=
  ⟨p.key,p.concluded.atTime,f⟩

def paper : Form.DeclarationFacts := {actualDocument := .yes,handwrittenNameSignature := .yes}
def signedFile : Form.DeclarationFacts := {actualElectronicDocument := .yes,addedName := .yes,ownQualifiedSignature := .yes}

def singleNotary : Form.Facts :=
  {declarations := .single {},jointNotarialRecording := .yes}

def fullNotary : Form.Facts :=
  {declarations := .bilateral {} {},jointNotarialRecording := .yes}

def record (p : Promise) (method : IssuingMethod) : Instrument :=
  ⟨p.key,"Eigens zugeordnetes Formdossier: " ++ p.key.contract,p.concluded.atTime,.yes,method⟩

def paperCase : Review :=
  ⟨contract,.statutoryWriting .yes,ordinaryPurpose contract,record contract (.paper paper),.yes⟩

def qesCase : Review :=
  {paperCase with instrument := record contract (.qualifiedElectronic signedFile)}

def maintenance : Review :=
  {qesCase with maintenance := ordinaryPurpose contract .yes}

def beforeDivorce : Review :=
  {paperCase with
    governing := .higher contract.key (.preDivorceSupport1585c "Scheidungsverfahren 24 F 11" .yes .yes)
    maintenance := ordinaryPurpose contract .yes}

def notarialBeforeDivorce : Review :=
  {beforeDivorce with instrument := record contract (.notarized fullNotary)}

def judicialSettlement : Review :=
  let form : Form.Facts := {
    declarations := .bilateral {} {}
    jointNotarialRecording := .no
    judicialSettlement := .yes
    declarationsInProtocol := .yes
    protocolMeetsZPO := .yes }
  {beforeDivorce with instrument := record contract (.notarized form)}

def land : ContractObligations.LandFacts :=
  {asOf := contract.asOf,contract := contract.concluded,parcel := "Gemarkung 41, Flurstück 16",commitment := .transferOwnership}

def landCase : Review :=
  {paperCase with governing := .higher contract.key (.landContract311b land .yes)}

def electronicCertification : Review :=
  let certified := {signedFile with certifiedQualifiedSignature := .yes}
  let facts : Form.Facts := {declarations := .single certified}
  {qesCase with instrument := record contract (.publiclyAuthenticatedAsWriting facts .yes)}

def giftMoment : Moment := ⟨PlainDate.ofYearMonthDayClip 2026 9 1,960⟩
def giftAsOf : Moment := ⟨PlainDate.ofYearMonthDayClip 2026 9 2,0⟩
def giftContract : Promise :=
  let t := giftMoment.tick?.getD 0
  let a := giftAsOf.tick?.getD 0
  let k : PromiseKey := ⟨entitlement,"Vertrag R19-S","Schenkungsversprechen R19-S","Schenkweise Rente R19-S"⟩
  ⟨k,event "Zugeordnete Erklärung vor dem schenkweisen Vertrag" (t-15),event k.contract t,a,.yes,.yes,.unknown,.yes⟩

def gift : GiftAgreementAndForm.GiftPromise :=
  let k := giftContract.key
  ⟨⟨k.contract,k.annuity.debtor,k.annuity.creditor,k.part⟩,k.declaration,k.part,.giftPromise,.occurred giftMoment,.yes,.yes⟩

def giftCase : Review :=
  ⟨giftContract,.higher giftContract.key (.giftPromise518 gift ⟨gift.ref,giftAsOf,.yes⟩),ordinaryPurpose giftContract,
    record giftContract (.notarized singleNotary),.yes⟩

def laterSeparatedNotary : Form.Facts :=
  { declarations := .bilateral {} {}
    jointNotarialRecording := .no
    judicialSettlement := .no
    recordedOffer := .yes
    offerRecordedAt := some 65
    recordedAcceptance := .yes
    acceptanceRecordedAt := some 69 }

def timelySeparatedNotary : Form.Facts :=
  {laterSeparatedNotary with offerRecordedAt := some 41, acceptanceRecordedAt := some 45}

def independentJointNotary : Form.Facts :=
  {laterSeparatedNotary with jointNotarialRecording := .yes}

theorem an_identified_paper_promise_is_sufficient_and_missing_form_is_separate :
    paperCase.standardWriting.established = true ∧
      paperCase.formedInDueForm.established = true ∧
      paperCase.defectAtConclusion.established false = true ∧
      ({paperCase with instrument.method := .unwritten .yes}.defectAtConclusion).established = true ∧
      isOpen ({paperCase with instrument.method := .unwritten .yes, lawfullyCompleteRecordAtConclusion := .unknown}.defectAtConclusion) = true ∧
      isOpen ({paperCase with instrument.promise.declaration := "Andere Erklärung"}.defectAtConclusion) = true := by decide +kernel

theorem electronic_form_depends_on_the_precise_family_maintenance_purpose :
    qesCase.formedInDueForm.established = true ∧
      maintenance.electronicExclusion.established = true ∧
      maintenance.defectAtConclusion.established = true ∧
      ({maintenance with instrument.method := .paper paper}.formedInDueForm).established = true ∧
      isOpen ({qesCase with maintenance.servesFamilyMaintenanceInThisPart := .unknown}.formedInDueForm) = true ∧
      isOpen ({qesCase with maintenance.promise.part := "Anderer Rentenanteil"}.formedInDueForm) = true ∧
      electronicCertification.formedInDueForm.established = true := by decide +kernel

theorem the_actual_statutory_priority_checks_the_required_contract_scope :
    beforeDivorce.specialStandard.established = true ∧
      beforeDivorce.standardWriting.established false = true ∧
      beforeDivorce.defectAtConclusion.established = true ∧
      notarialBeforeDivorce.formedInDueForm.established = true ∧
      judicialSettlement.formedInDueForm.established = true ∧
      landCase.specialStandard.established = true ∧
      ({landCase with instrument.method := .notarized singleNotary}.defectAtConclusion).established = true ∧
      ({landCase with instrument.method := .notarized fullNotary}.formedInDueForm).established = true ∧
      giftCase.formedInDueForm.established = true ∧
      ({giftCase with instrument.method := .paper paper}.defectAtConclusion).established = true := by decide +kernel

theorem later_separate_notarial_records_do_not_establish_form_at_an_earlier_contract :
    ({paperCase with instrument.method := .notarized laterSeparatedNotary}.defectAtConclusion).established = true ∧
      ({beforeDivorce with instrument.method := .notarized laterSeparatedNotary}.defectAtConclusion).established = true ∧
      ({beforeDivorce with instrument.method := .notarized timelySeparatedNotary}.formedInDueForm).established = true ∧
      ({paperCase with instrument.method := .notarized independentJointNotary}.formedInDueForm).established = true := by
  decide +kernel

private def formRow (id description : String) (r : Review) : PackageCase :=
  row "annuity-form" id description r.promise.asOf r.findings

def cases : List PackageCase := [
  formRow "signed-promisor-alone" "Sven unterzeichnet das konkrete Papier mit seinem Namen. Die passende anderweitig gebildete Annahme ist eigens festgestellt." paperCase,
  formRow "oral-and-closed-form-file" "Die vollständig beurteilte Rentenerklärung wurde ausschließlich mündlich erteilt. Eine andere Formvorschrift ist nicht einschlägig."
    {paperCase with instrument.method := .unwritten .yes},
  formRow "wrong-document" "Die Urkunde betrifft eine andere Erklärung. Die Formlage des konkreten Leibrentenversprechens bleibt ungeklärt."
    {paperCase with instrument.promise.declaration := "Anderes Rentenversprechen"},
  formRow "ordinary-qes" "Eine eigene qualifizierte elektronische Signatur ist bestätigt. Dieser Rententeil dient konkret keinem familienrechtlichen Unterhalt." qesCase,
  formRow "maintenance-qes-excluded" "Das qualifiziert elektronische Versprechen betrifft gerade familienrechtlichen Unterhalt. Es gibt nach vollständig überprüfter Akte keinen anderen Formbeleg." maintenance,
  formRow "family-purpose-unknown" "Die persönliche qualifizierte elektronische Signatur ist belegt. Die rechtliche Zweckbestimmung des einzelnen Rententeils ist ungeklärt."
    {qesCase with maintenance.servesFamilyMaintenanceInThisPart := .unknown},
  formRow "maintenance-paper" "Der familienrechtliche Unterhalt wird in der konkret unterschriebenen Papierurkunde versprochen. Eine besondere gesetzliche Form ist für diesen Fall geprüft ausgeschlossen."
    {maintenance with instrument.method := .paper paper},
  formRow "certified-equivalent" "Die konkret zugeordnete qualifizierte elektronische Signatur ist zusätzlich öffentlich beglaubigt. Die rechtliche Verfügbarkeit des hier einschlägigen Schriftformäquivalents ist belegt."
    electronicCertification,
  formRow "post-divorce-support-agreement-before-finality" "Die Vereinbarung zum Unterhalt nach Scheidung wurde vor Rechtskraft geschlossen. Die einzelne Papierunterschrift ersetzt die in diesem Fall vorgeschriebene notarielle Form des Vertrags nicht."
    beforeDivorce,
  formRow "actual-notary-of-that-family-agreement" "Der gesamte vor Rechtskraft geschlossene Unterhaltsvertrag wurde nachweisbar beurkundet." notarialBeforeDivorce,
  formRow "court-settlement-of-that-family-agreement" "Der konkret formersetzende gerichtliche Vergleich über die Unterhaltsvereinbarung wurde mit beiden Erklärungen protokolliert." judicialSettlement,
  formRow "land-contract-governs-and-both-declarations-are-recorded" "Das genaue Rentenversprechen gehört zum beurkundungsbedürftigen Grundstücksvertrag. Die gesamte Vereinbarung wurde notariell beurkundet."
    {landCase with instrument.method := .notarized fullNotary},
  formRow "gift-rent-promise-notarized-by-promisor" "Die Leibrente ist schenkweise versprochen. Für genau die Leistung und Erklärung ist die notarielle Beurkundung des Versprechenden belegt."
    giftCase,
  formRow "separate-notarial-records-after-conclusion"
    "Die getrennten Beurkundungen von Antrag und Annahme fanden erst nach dem Zeitpunkt des geprüften Vertragsschlusses statt."
    {paperCase with instrument.method := .notarized laterSeparatedNotary},
  formRow "timely-separated-records-for-higher-form"
    "Die einzeln dokumentierte Annahme liegt beim Vertragsschluss vor und folgt dem schon beurkundeten Antrag. Beide gehören zu dieser Unterhaltsvereinbarung."
    {beforeDivorce with instrument.method := .notarized timelySeparatedNotary}]

def package : Package :=
  ⟨"annuity-promise-form","Schriftform, andere Formvorschriften und familienrechtlicher Unterhalt beim Leibrentenversprechen",cases⟩

end GermanLegalLean.BGB.AnnuityPromiseFormCases
