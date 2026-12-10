import GermanLegalLean.Statutes.BGB.TortFoundations
import GermanLegalLean.Statutes.BGB.PaidBusinessManagement
import GermanLegalLean.Statutes.BGB.CaseEvidence

namespace GermanLegalLean.BGB.OfficialDutyLiability

open TortFoundations (Harm IncidentKey)
open PerformanceBreach (Occurrence)
open SuretyAgreement (fact gap)
open PaidBusinessManagement (chronology)

abbrev breachedDutySource := "bgb.839.1.1.intentional_or_negligent_breach_of_official_duty_owed_to_the_third_party"
abbrev subsidiaritySource := "bgb.839.1.2.negligence_only_requires_unavailability_of_other_compensation"
abbrev decisionsSource := "bgb.839.2.1.judgment_privilege_requires_criminal_official_breach_for_liability"
abbrev delaySource := "bgb.839.2.2.unlawful_refusal_or_delay_does_not_benefit_from_judgment_privilege"
abbrev remedySource := "bgb.839.3.1.culpable_failure_to_use_a_remedy_that_would_avert_the_damage_excludes_compensation"
-- Der Paketquellenbezug an diesem Anker enthält Art. 34 Satz 1 GG als Originalfundstelle.
abbrev authoritySource := breachedDutySource

/-- Die besondere Kausalkette wird durch die jeweilige Anspruchsnorm geprüft. -/
def observedDamage (harm : Harm) (asOf : Tick) (source : String) : Guard :=
  .all [.check "Handlung, Schadensposition und beide Beteiligte sind konkret bestimmt"
      (harm.key.identified && harm.key.conductId == harm.conduct.name),
    harm.conduct.observed asOf "Festgestellte Amtshandlung, Unterlassung oder Gutachtenerstattung" [source],
    harm.damage.observed asOf "Tatsächlicher Eintritt des konkret bezeichneten Schadens" [source],
    chronology source [harm.conduct,harm.damage],
    .check "Die geprüfte Handlung lag spätestens beim Schadenseintritt vor" (harm.conduct.atTime ≤ harm.damage.atTime),
    fact source "Die bezeichnete Schadensposition ist tatsächlich eingetreten" harm.actualInjuryOrEconomicDamage,
    fact source "Die gepinnte Normfassung ist für den konkreten Vorgang anwendbar" harm.pinnedLawApplies]

structure DutyAtOffice where
  incident : IncidentKey
  office : String
  relevantDuty : String
  consideredAtConduct : Tick
  wasAnOfficialInTheRelevantLegalSense : Evidence := .unknown
  dutyWasOwedToThisThirdParty : Evidence := .unknown
  specificallyBreachedThisDuty : Evidence := .unknown
  damageCausedByTheOfficialBreach : Evidence := .unknown
  deriving Repr

def DutyAtOffice.applies (duty : DutyAtOffice) (harm : Harm) (asOf : Tick) : Guard :=
  if duty.incident != harm.key || duty.consideredAtConduct != harm.conduct.atTime ||
      duty.office.isEmpty || duty.relevantDuty.isEmpty then
    gap breachedDutySource "Amtsstellung, Amtspflicht und gegenüber genau dem Dritten begangene Pflichtverletzung"
  else .all [observedDamage harm asOf breachedDutySource,
    fact breachedDutySource ("Die handelnde Person war für diese Tätigkeit Beamter im haftungsrechtlichen Sinn " ++ duty.office)
      duty.wasAnOfficialInTheRelevantLegalSense,
    fact breachedDutySource "Die konkrete Amtspflicht war gerade auch der geschädigten Person gegenüber zu erfüllen"
      duty.dutyWasOwedToThisThirdParty,
    fact breachedDutySource ("Die konkret geschuldete Amtspflicht wurde verletzt " ++ duty.relevantDuty) duty.specificallyBreachedThisDuty,
    fact breachedDutySource "Der konkrete Schaden folgt aus dieser Amtspflichtverletzung" duty.damageCausedByTheOfficialBreach]

structure OfficialFault where
  incident : IncidentKey
  duty : String
  atConduct : Tick
  intent : Evidence := .unknown
  negligence : Evidence := .unknown
  deriving Repr

def OfficialFault.applies (fault : OfficialFault) (duty : DutyAtOffice) (harm : Harm) (value : Evidence)
    (label source : String) : Guard :=
  if fault.incident != harm.key || fault.atConduct != harm.conduct.atTime || fault.duty != duty.relevantDuty then
    gap source "Verschulden bei der tatsächlich geprüften Amtspflichtverletzung"
  else fact source label value

structure OtherCompensation where
  incident : IncidentKey
  examinedAt : Tick
  legallyObtainableForThisSameLoss : Evidence := .unknown
  deriving Repr

def OtherCompensation.available (other : OtherCompensation) (harm : Harm) (asOf : Tick) : Guard :=
  if other.incident != harm.key || other.examinedAt != asOf then
    gap subsidiaritySource "Anderweitig tatsächlich erlangbarer Ersatz für genau diesen Schaden und Stichtag"
  else fact subsidiaritySource "Die geschädigte Person kann für diesen Schadensumfang auf andere Weise Ersatz erlangen"
    other.legallyObtainableForThisSameLoss

inductive JudicialFunction where
  | judgment (proceeding : String) (operativeDecision : Occurrence) (isJudgmentInLegalMatter : Evidence)
  | refusalOrDelay (unlawfulRefusalOrDelayOfOffice : Evidence)
  | otherOfficeAct (judgmentPrivilegeCannotApply : Evidence)
  | unknown | disputed
  deriving Repr

structure JudicialContext where
  incident : IncidentKey
  duty : String
  function : JudicialFunction
  deriving Repr

def JudicialContext.privileged (record : JudicialContext) (duty : DutyAtOffice) (harm : Harm) (asOf : Tick) : Guard :=
  if record.incident != harm.key || record.duty != duty.relevantDuty then
    gap decisionsSource "Einordnung der konkret bezeichneten Amtspflichtverletzung als Urteil, sonstige Handlung oder Unterlassen"
  else match record.function with
  | .judgment proceeding decision judged =>
    if proceeding.isEmpty || decision.name != harm.conduct.name then gap decisionsSource "Konkretes Urteil im bezeichneten Verfahren"
    else .all [decision.observed asOf "Festgestelltes Urteil in der konkreten Rechtssache" [decisionsSource],
      chronology decisionsSource [decision,harm.conduct],
      fact decisionsSource "Die Amtspflichtverletzung geschah bei einem Urteil im haftungsrechtlichen Sinn" judged]
  | .refusalOrDelay checked =>
    if checked == .no then gap delaySource "Einordnung der Amtshandlung nach widerlegter Verweigerung oder Verzögerung"
    else .deny (fact delaySource "Die Pflichtverletzung besteht in der amtspflichtwidrigen Verweigerung oder Verzögerung" checked)
  | .otherOfficeAct checked =>
    if checked == .no then gap decisionsSource "Einschlägigkeit des Urteilsprivilegs bei widerlegter anderer Amtshandlung"
    else .deny (fact decisionsSource "Für die konkret geprüfte Amtshandlung ist das Urteilsprivileg ausdrücklich ausgeschlossen" checked)
  | .unknown => gap decisionsSource "Rechtliche Einordnung hinsichtlich des besonderen Haftungsmaßstabs für Urteile"
  | .disputed => fact decisionsSource "Einordnung hinsichtlich des Urteilsprivilegs ist streitig" .disputed

structure CriminalOfficialBreach where
  incident : IncidentKey
  duty : String
  qualification : String
  theConcreteDutyBreachConstitutesACriminalOffence : Evidence := .unknown
  deriving Repr

def CriminalOfficialBreach.exception (crime : CriminalOfficialBreach) (duty : DutyAtOffice) (harm : Harm) : Guard :=
  if crime.incident != harm.key || crime.duty != duty.relevantDuty || crime.qualification.isEmpty then
    gap decisionsSource "Strafrechtliche Beurteilung gerade der festgestellten Amtspflichtverletzung"
  else fact decisionsSource ("Die konkret erfasste Pflichtverletzung besteht in der bezeichneten Straftat " ++ crime.qualification)
    crime.theConcreteDutyBreachConstitutesACriminalOffence

structure LegalRemedy where
  incident : IncidentKey
  person : String
  remedy : String
  applicableBeforePreventionBecameImpossible : Evidence := .unknown
  omittedThisRemedy : Evidence := .unknown
  omittedCulpably : Evidence := .unknown
  wouldHaveAvertedThisDamage : Evidence := .unknown
  deriving Repr

def LegalRemedy.precludes (remedy : LegalRemedy) (harm : Harm) (source : String) : Guard :=
  if remedy.incident != harm.key || remedy.person != harm.key.injured || remedy.remedy.isEmpty then
    gap source "Rechtsbehelf gerade der geschädigten Person zur Vermeidung genau dieses Schadens"
  else .all [fact source ("Der konkret geprüfte Rechtsbehelf war wirksam verfügbar " ++ remedy.remedy)
      remedy.applicableBeforePreventionBecameImpossible,
    fact source "Die geschädigte Person hat die Nutzung dieses Rechtsbehelfs tatsächlich unterlassen" remedy.omittedThisRemedy,
    fact source "Die Unterlassung war vorsätzlich oder fahrlässig" remedy.omittedCulpably,
    fact source "Der Gebrauch des konkret geprüften Rechtsbehelfs hätte gerade diesen Schaden abgewendet"
      remedy.wouldHaveAvertedThisDamage]

structure RemedyFile where
  incident : IncidentKey
  examinedAt : Tick
  candidates : List LegalRemedy
  allRelevantRemediesExamined : Evidence := .unknown
  deriving Repr

private def LegalRemedy.merge (first second : LegalRemedy) : LegalRemedy :=
  { first with
    applicableBeforePreventionBecameImpossible := CaseEvidence.merge first.applicableBeforePreventionBecameImpossible
      second.applicableBeforePreventionBecameImpossible
    omittedThisRemedy := CaseEvidence.merge first.omittedThisRemedy second.omittedThisRemedy
    omittedCulpably := CaseEvidence.merge first.omittedCulpably second.omittedCulpably
    wouldHaveAvertedThisDamage := CaseEvidence.merge first.wouldHaveAvertedThisDamage second.wouldHaveAvertedThisDamage }

def RemedyFile.precludes (file : RemedyFile) (harm : Harm) (asOf : Tick) (source : String := remedySource) : Guard :=
  if file.incident != harm.key || file.examinedAt != asOf then
    gap source "Prüfung des vermeidbaren konkreten Schadens und der geeigneten Rechtsbehelfe zum Stichtag"
  else
    let relevant := file.candidates.filter (fun item => item.incident == harm.key && item.person == harm.key.injured)
    let findings := relevant.map (fun first =>
      (relevant.foldl (fun merged second =>
        if second.remedy == first.remedy then merged.merge second else merged) first).precludes harm source)
    .any (findings ++
      [fact source "Ein weiterer noch nicht erfasster Rechtsbehelf könnte den gesetzlichen Ausschluss tragen"
        (absentEvidence file.allRelevantRemediesExamined)])

structure OfficialClaim where
  harm : Harm
  duty : DutyAtOffice
  fault : OfficialFault
  alternative : OtherCompensation
  judicial : JudicialContext
  offence : CriminalOfficialBreach
  remedies : RemedyFile
  deriving Repr

def OfficialClaim.intentional (claim : OfficialClaim) (asOf : Tick) : Guard :=
  .all [claim.duty.applies claim.harm asOf,
    claim.fault.applies claim.duty claim.harm claim.fault.intent "Die Amtspflicht wurde vorsätzlich verletzt" breachedDutySource]

def OfficialClaim.negligenceWithoutOtherRecovery (claim : OfficialClaim) (asOf : Tick) : Guard :=
  .all [claim.duty.applies claim.harm asOf,
    claim.fault.applies claim.duty claim.harm claim.fault.negligence "Die Amtspflicht wurde fahrlässig verletzt" subsidiaritySource,
    .deny (claim.alternative.available claim.harm asOf)]

def OfficialClaim.compensation (claim : OfficialClaim) (asOf : Tick) : Guard :=
  .all [.any [claim.intentional asOf,claim.negligenceWithoutOtherRecovery asOf],
    .any [.deny (claim.judicial.privileged claim.duty claim.harm asOf),claim.offence.exception claim.duty claim.harm],
    .deny (claim.remedies.precludes claim.harm asOf)]

structure EntrustedPublicOffice where
  incident : IncidentKey
  actor : String
  office : String
  authority : String
  authorityAtConduct : Tick
  actedInExerciseOfThisEntrustedPublicOffice : Evidence := .unknown
  publicAuthorityIsLegallyResponsibleForThatOffice : Evidence := .unknown
  deriving Repr

def EntrustedPublicOffice.functionInScope (record : EntrustedPublicOffice) (claim : OfficialClaim) : Guard :=
  if record.incident != claim.harm.key || record.actor != claim.harm.key.responsible || record.office != claim.duty.office ||
      record.authorityAtConduct != claim.harm.conduct.atTime then
    gap authoritySource "Tätigkeit gerade in Ausübung des konkret anvertrauten öffentlichen Amts nach Art. 34 Satz 1 GG"
  else fact authoritySource "Die Person handelte in Ausübung des ihr konkret anvertrauten öffentlichen Amts nach Art. 34 Satz 1 GG"
    record.actedInExerciseOfThisEntrustedPublicOffice

def EntrustedPublicOffice.publicEntityLiability (record : EntrustedPublicOffice) (claim : OfficialClaim) (asOf : Tick) : Guard :=
  .all [claim.compensation asOf,record.functionInScope claim,
    if record.authority.isEmpty then gap authoritySource "Für die konkrete Tätigkeit einschlägiger öffentlicher Dienstträger"
    else fact authoritySource ("Die für dieses Amt grundsätzlich verantwortliche Körperschaft nach Art. 34 Satz 1 GG ist " ++ record.authority)
      record.publicAuthorityIsLegallyResponsibleForThatOffice]

def EntrustedPublicOffice.directPersonalLiability (record : EntrustedPublicOffice) (claim : OfficialClaim) (asOf : Tick) : Guard :=
  .all [claim.compensation asOf,.deny (record.functionInScope claim)]

end GermanLegalLean.BGB.OfficialDutyLiability
