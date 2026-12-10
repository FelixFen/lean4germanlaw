import GermanLegalLean.Statutes.HGB.ProcurationRegistration
import GermanLegalLean.Statutes.HGB.ProcurationLifecycleCases
import GermanLegalLean.Statutes.HGB.CommercialRegisterFilingCases
import GermanLegalLean.Statutes.HGB.CommercialRegisterPublicityCases

namespace GermanLegalLean.HGB.ProcurationRegistration
namespace Examples

def owner := ProcurationLifecycle.Examples.owner
def court := CommercialRegister.Examples.official.collection.keeper
def active : Review := ⟨ProcurationLifecycle.Examples.active,"Prokura A",owner,"HRA 123",court⟩
def invalid : Review := { active with lifecycle := { active.lifecycle with procurist := "Nicht bestellte Person" } }
def collectiveLifecycle := { active.lifecycle with grant := ProcurationGrant.Examples.collective }
def collective : Review := { active with lifecycle := collectiveLifecycle }
def extinct : Review := { active with lifecycle := ProcurationLifecycle.Examples.revoked }
def holderDied : Review := { active with lifecycle := ProcurationLifecycle.Examples.holderDied }
def procuristDied : Review := { active with lifecycle := ProcurationLifecycle.Examples.procuristDied }
def grantApplication : Application :=
  ⟨CommercialRegisterFiling.Examples.standard,active.registerSheet,active.grantId,active.lifecycle.procurist,
    owner,owner,.yes,.grant false⟩
def collectiveApplication : Application := { grantApplication with event := .grant true }
def endApplication : Application := { grantApplication with event := .extinction }
def wrongSheet : Application := { grantApplication with sheet := "HRA 999" }
def wrongGrant : Application := { grantApplication with grantId := "Prokura B" }
def wrongPerson : Application := { grantApplication with procurist := "Andere Person" }
def wrongHolder : Application := { grantApplication with filedFor := "Andere Inhaberin" }
def wrongCourt : Review := { active with competentCourt := "Anderes Registergericht" }
def byRepresentative : Application := { grantApplication with applicant := "Befugte Vertreterin" }
def unauthorised : Application := { byRepresentative with authorisedForFiling := .no }
def paper : Application := { grantApplication with form := CommercialRegisterFiling.Examples.writtenOnly }
def unsigned : Application := { endApplication with form := CommercialRegisterFiling.Examples.ordinarySignature }
def beforeGrantForm := { grantApplication.form with filing := {
  grantApplication.form.filing with acted := .occurred ⟨date("2026-03-01"),0⟩ } }
def prematureGrant : Application := { grantApplication with form := beforeGrantForm }
def beforeExtinctionForm := { endApplication.form with filing := {
  endApplication.form.filing with acted := .occurred ⟨date("2026-03-10"),0⟩ } }
def prematureEnd : Application := { endApplication with form := beforeExtinctionForm }
def relianceContext := { CommercialRegisterPublicity.Examples.caseFacts with
  assessment := active.assessment
  partyInWhoseAffairs := owner
  factId := extinct.extinctionFactId
  transactionTime := ⟨date("2026-03-18"),0⟩
  registry := .ordinary court }
def omittedEntry := { CommercialRegisterPublicity.Examples.noEntry with
  facts := relianceContext, subjectId := relianceContext.factId, court := court }
def omitted : CommercialRegisterPublicity.NegativePublicity := ⟨omittedEntry,.no⟩
def goodFaith : ExtinctionReliance := ⟨⟨omitted,.yes,.no,.no,.no⟩,.yes⟩
def knew : ExtinctionReliance := { goodFaith with reliance := {
  goodFaith.reliance with publicity := { omitted with knowsTrueFact := .yes } } }
def collusion : ExtinctionReliance := { goodFaith with reliance := { goodFaith.reliance with collusion := .yes } }
def priorAppearanceOpen : ExtinctionReliance := { goodFaith with legallyRelevantPriorGrantDisclosure := .unknown }

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem grant_duty_follows_effective_appointment_before_any_filing :
    active.grantDuty.established ∧ invalid.grantDuty.established false ∧
    !(prematureGrant.reportsGrant active).established ∧ (grantApplication.reportsGrant active).established := by decide

theorem collective_grant_requires_disclosure_of_collective_mode :
    collective.collectiveDuty.established ∧ active.collectiveDuty.established false ∧
    (grantApplication.reportsGrant collective).established ∧
    (grantApplication.reportsCollectiveGrant collective).established false ∧
    (collectiveApplication.reportsCollectiveGrant collective).established := by decide

theorem extinction_duty_requires_actual_end_and_same_certified_filing :
    extinct.extinctionDuty.established ∧ holderDied.extinctionDuty.established false ∧
    procuristDied.extinctionDuty.established ∧ (endApplication.reportsExtinction extinct).established ∧
    (unsigned.reportsExtinction extinct).established false ∧ (prematureEnd.reportsExtinction extinct).established false := by decide

theorem omission_may_protect_third_party_despite_material_extinction :
    extinct.extinctionDuty.established ∧ (goodFaith.protected extinct).established ∧
    (knew.protected extinct).established false ∧ (collusion.protected extinct).established false ∧
    (goodFaith.protected active).established false := by decide

private def row (id details : String) (r : Review) (a : Application := grantApplication)
    (thirdParty : ExtinctionReliance := goodFaith) : BGB.PackageCase :=
  ⟨"hgb-procuration-registration-" ++ id,details,[
    r.assessment.finding grantSource [grantSource] "Die Erteilung der Prokura ist zur Eintragung anzumelden" r.grantDuty,
    r.assessment.finding "grant-filed" [grantSource] "Die Erteilung ist formgerecht für das richtige Registerblatt angemeldet"
      (a.reportsGrant r),
    r.assessment.finding collectiveSource [collectiveSource] "Die gemeinschaftliche Bestellung ist mit anzumelden"
      r.collectiveDuty,
    r.assessment.finding "collective-grant-filed" [collectiveSource] "Die Anmeldung weist die Gesamtprokura aus"
      (a.reportsCollectiveGrant r),
    r.assessment.finding endSource [endSource] "Das materielle Erlöschen der Prokura ist zur Eintragung anzumelden"
      r.extinctionDuty,
    r.assessment.finding "extinction-filed" [endSource] "Die Anmeldung des Erlöschens erfüllt die Anmeldevoraussetzungen"
      (a.reportsExtinction r),
    r.assessment.finding "third-party-protected" [endSource,CommercialRegisterPublicity.omissionSource]
      "Die fehlende Kundgabe des Erlöschens kann dem Dritten im konkreten Geschäft nicht entgegengehalten werden"
      (thirdParty.protected r)],r.lifecycle.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "grant" "Die wirksam erteilte Einzelprokura wird öffentlich beglaubigt und elektronisch angemeldet." active,
  row "invalid-grant" "Die Anmeldung betrifft eine Person, der keine Prokura erteilt wurde." invalid,
  row "premature-grant-application" "Die Anmeldung der Erteilung geht vor der wirksamen Erteilung ein." active prematureGrant,
  row "wrong-sheet" "Die Anmeldung betrifft das unzutreffende Registerblatt." active wrongSheet,
  row "wrong-grant" "Die Anmeldung bezeichnet eine andere Prokura." active wrongGrant,
  row "wrong-person" "Die Anmeldung nennt einen anderen Prokuristen." active wrongPerson,
  row "wrong-holder" "Die Anmeldung wird für einen anderen Geschäftsinhaber abgegeben." active wrongHolder,
  row "wrong-court" "Die elektronische Anmeldung geht einem unzuständigen Gericht zu." wrongCourt,
  row "by-representative" "Die befugte Vertreterin meldet die Prokura für den Inhaber an." active byRepresentative,
  row "unauthorised" "Die anmeldende Person ist hierzu nicht befugt." active unauthorised,
  row "paper" "Die Anmeldung erfolgt lediglich auf Papier." active paper,
  row "collective" "Die formgerechte Anmeldung weist die Gesamtprokura ausdrücklich aus." collective collectiveApplication,
  row "missing-mode" "Der Prokurist wird angemeldet. Die erteilte Gesamtprokura fehlt in der Anmeldung." collective,
  row "extinction" "Der Inhaber meldet den bereits wirksam gewordenen Widerruf formgerecht an." extinct endApplication,
  row "premature-extinction-application" "Die als erfolgt bezeichnete Beendigung liegt bei Einreichung noch in der Zukunft." extinct prematureEnd,
  row "unauthenticated-extinction" "Der Widerruf war wirksam. Die Anmeldung trägt lediglich eine einfache Unterschrift." extinct unsigned,
  row "principal-death" "Nach dem Tod des Geschäftsinhabers besteht die Prokura trotz einer Erlöschensanmeldung fort." holderDied endApplication,
  row "procurist-death" "Der Tod der Prokuristin und das daraus folgende Erlöschen sind belegt." procuristDied endApplication,
  row "known-omission" "Der Geschäftsgegner kennt das noch nicht offengelegte Erlöschen." extinct grantApplication knew,
  row "collusion" "Der frühere Prokurist und der Geschäftsgegner wirken bewusst zum Nachteil des Vertretenen zusammen." extinct grantApplication collusion,
  row "prior-disclosure-open" "Die Rechtsscheingrundlage der früheren Erteilung ist ungeklärt." extinct grantApplication priorAppearanceOpen
]

end Examples

def package : BGB.Package :=
  ⟨"procuration-registration","Anmeldung der Erteilung, Gesamtprokura und Erlöschen nach § 53 HGB",Examples.cases⟩

end GermanLegalLean.HGB.ProcurationRegistration
