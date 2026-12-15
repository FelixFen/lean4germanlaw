import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.AGG.CivilNonDiscrimination

open BGB (Branch Package PackageCase)

abbrev massSource := "agg.19.1.1.mass-transactions"
abbrev insuranceTransactionsSource := "agg.19.1.2.private-insurance-transactions"
abbrev inadmissibleSource := "agg.19.1.1.inadmissible-in-mass-and-insurance"
abbrev raceOtherSource := "agg.19.2.1.race-ethnic-also-other-obligations"
abbrev housingSource := "agg.19.3.1.housing-social-structures-permissible"
abbrev familySource := "agg.19.4.1.family-inheritance-excluded"
abbrev closenessSource := "agg.19.5.1.special-closeness-excluded"
abbrev smallLandlordSource := "agg.19.5.3.small-landlord-regularly-no-mass"
abbrev objectiveSource := "agg.20.1.1.objective-reason-no-violation"
abbrev pregnancySource := "agg.20.2.1.pregnancy-costs-never-different-premiums"
abbrev insuranceRiskSource := "agg.20.2.2.insurance-risk-adequate-only"
abbrev removalSource := "agg.21.1.1.removal-of-impairment"
abbrev injunctionSource := "agg.21.1.2.injunction-if-further-impairment-feared"
abbrev damagesSource := "agg.21.2.1.damages-unless-not-responsible"
abbrev noDamagesSource := "agg.21.2.2.no-damages-if-not-responsible"
abbrev nonpecuniarySource := "agg.21.2.3.nonpecuniary-compensation"
abbrev noInvocationSource := "agg.21.4.1.no-invocation-of-deviating-agreement"
abbrev deadlineSource := "agg.21.5.1.two-months-deadline"
abbrev lateSource := "agg.21.5.2.late-claim-only-without-fault"
abbrev burdenSource := "agg.22.1.burden-shift-on-indicia"

/-! ## § 19 Zivilrechtliches Benachteiligungsverbot

Der Grund ist als Zahl codiert: 1 = Rasse oder ethnische Herkunft,
2 = Geschlecht, 3 = Religion, 4 = Behinderung, 5 = Alter,
6 = sexuelle Identität (Reihenfolge des § 19 Abs. 1). -/

structure CivilRec where
  subject : String
  ground : Nat
  fieldNr5to8 : Evidence := .unknown
  isMassTransaction : Evidence := .unknown
  isPrivateInsurance : Evidence := .unknown
  inCivilObligation : Evidence := .unknown
  housingSocialStructureAim : Evidence := .unknown
  familyOrInheritance : Evidence := .unknown
  specialCloseness : Evidence := .unknown
  rentedUnitsTotal : Nat := 0
  permanentRental : Evidence := .unknown
  riskAdequateCalculation : Evidence := .unknown
  pregnancyMaternityCosts : Evidence := .unknown
  objectiveReason : Evidence := .unknown
  deriving Repr

private def CivilRec.section19Scope (c : CivilRec) : Guard := .all [
  .deny (.fact "Das Schuldverhältnis ist ein familien- oder erbrechtliches Schuldverhältnis"
    c.familyOrInheritance [familySource]),
  .deny (.fact "Es wird ein besonderes Nähe- oder Vertrauensverhältnis der Parteien oder ihrer Angehörigen begründet"
    c.specialCloseness [closenessSource])]

def CivilRec.massInadmissible (c : CivilRec) : Guard := .all [
  .check "Das zivilrechtliche Schuldverhältnis ist bezeichnet" !c.subject.isEmpty,
  .check "Der Benachteiligungsgrund hat den Code 1 bis 6" (1 <= c.ground && c.ground <= 6),
  .fact "Die Benachteiligung erfolgt bei der Begründung, Durchführung oder Beendigung eines zivilrechtlichen Schuldverhältnisses"
    c.inCivilObligation [inadmissibleSource],
  .fact "Das Schuldverhältnis kommt typischerweise ohne Ansehen der Person zu vergleichbaren Bedingungen in einer Vielzahl von Fällen zustande (Massengeschäft)"
    c.isMassTransaction [massSource],
  c.section19Scope]

def CivilRec.insuranceInadmissible (c : CivilRec) : Guard := .all [
  .check "Das zivilrechtliche Schuldverhältnis ist bezeichnet" !c.subject.isEmpty,
  .check "Der Benachteiligungsgrund hat den Code 1 bis 6" (1 <= c.ground && c.ground <= 6),
  .fact "Die Benachteiligung erfolgt bei der Begründung, Durchführung oder Beendigung eines zivilrechtlichen Schuldverhältnisses"
    c.inCivilObligation [inadmissibleSource],
  .fact "Das Schuldverhältnis hat eine privatrechtliche Versicherung zum Gegenstand"
    c.isPrivateInsurance [insuranceTransactionsSource],
  c.section19Scope]

def CivilRec.raceEthnicOtherInadmissible (c : CivilRec) : Guard := .all [
  .check "Das zivilrechtliche Schuldverhältnis ist bezeichnet" !c.subject.isEmpty,
  .check "Der Grund ist Rasse oder ethnische Herkunft (Code 1)" (c.ground == 1),
  .fact "Es geht um ein sonstiges zivilrechtliches Schuldverhältnis im Sinne des § 2 Abs. 1 Nr. 5 bis 8"
    c.fieldNr5to8 [raceOtherSource],
  .fact "Die Benachteiligung erfolgt bei der Begründung, Durchführung oder Beendigung dieses Schuldverhältnisses"
    c.inCivilObligation [raceOtherSource],
  c.section19Scope]

def CivilRec.housingPermissible (c : CivilRec) : Guard := .all [
  .check "Die Vermietung von Wohnraum ist bezeichnet" !c.subject.isEmpty,
  .fact "Die Vermietung von Wohnraum ist ein zivilrechtliches Schuldverhältnis"
    c.inCivilObligation [housingSource],
  .fact "Die unterschiedliche Behandlung zielt auf die Schaffung und Erhaltung sozial stabiler Bewohnerstrukturen und ausgewogener Siedlungsstrukturen sowie ausgeglichener wirtschaftlicher, sozialer und kultureller Verhältnisse"
    c.housingSocialStructureAim [housingSource]]

def CivilRec.familyExcluded (c : CivilRec) : Guard := .all [
  .check "Das Schuldverhältnis ist bezeichnet" !c.subject.isEmpty,
  .fact "Das Schuldverhältnis ist ein familien- oder erbrechtliches Schuldverhältnis"
    c.familyOrInheritance [familySource]]

def CivilRec.closenessExcluded (c : CivilRec) : Guard := .all [
  .check "Das Schuldverhältnis ist bezeichnet" !c.subject.isEmpty,
  .fact "Es wird ein besonderes Nähe- oder Vertrauensverhältnis der Parteien oder ihrer Angehörigen begründet"
    c.specialCloseness [closenessSource]]

/-- § 19 Abs. 5 Satz 3 ist eine Regelvermutung („in der Regel“); ihr Vorliegen ist Eingabe. -/
def CivilRec.smallLandlordRegularNoMass (c : CivilRec) : Guard := .all [
  .check "Die Vermietung ist bezeichnet" !c.subject.isEmpty,
  .check "Der Vermieter vermietet insgesamt nicht mehr als 50 Wohnungen" (c.rentedUnitsTotal <= 50),
  .fact "Die Vermietung von Wohnraum erfolgt zum nicht nur vorübergehenden Gebrauch"
    c.permanentRental [smallLandlordSource]]

/-! ## § 20 Zulässige unterschiedliche Behandlung -/

def CivilRec.objectiveReasonNoViolation (c : CivilRec) : Guard := .all [
  .check "Das Schuldverhältnis ist bezeichnet" !c.subject.isEmpty,
  .check "Der Grund ist nicht Rasse oder ethnische Herkunft, sondern hat den Code 2 bis 6" (2 <= c.ground && c.ground <= 6),
  .fact "Für die unterschiedliche Behandlung liegt ein sachlicher Grund vor"
    c.objectiveReason [objectiveSource]]

def CivilRec.pregnancyCostsNeverDifferent (c : CivilRec) : Guard := .all [
  .check "Die Versicherung ist bezeichnet" !c.subject.isEmpty,
  .fact "Die Kosten stehen im Zusammenhang mit Schwangerschaft und Mutterschaft"
    c.pregnancyMaternityCosts [pregnancySource]]

def CivilRec.insuranceRiskAdequatePermissible (c : CivilRec) : Guard := .all [
  .check "Die Versicherung ist bezeichnet" !c.subject.isEmpty,
  .check "Der Grund ist Religion, Behinderung, Alter oder sexuelle Identität (Code 3 bis 6)"
    (3 <= c.ground && c.ground <= 6),
  .fact "Es geht um eine privatrechtliche Versicherung im Sinne des § 19 Abs. 1 Nr. 2"
    c.isPrivateInsurance [insuranceRiskSource],
  .fact "Die unterschiedliche Behandlung beruht auf anerkannten Prinzipien risikoadäquater Kalkulation"
    c.riskAdequateCalculation [insuranceRiskSource]]

def CivilRec.findings (c : CivilRec) : List (Branch String) :=
  [⟨"agg-19-1-mass-inadmissible", [inadmissibleSource, massSource, familySource, closenessSource], c.subject,
     "Die Benachteiligung ist bei einem Massengeschäft unzulässig.", c.massInadmissible, none⟩,
   ⟨"agg-19-1-insurance-inadmissible", [inadmissibleSource, insuranceTransactionsSource, familySource, closenessSource], c.subject,
     "Die Benachteiligung bei einer privatrechtlichen Versicherung ist unzulässig.", c.insuranceInadmissible, none⟩,
   ⟨"agg-19-2-race-ethnic-other-inadmissible", [raceOtherSource, familySource, closenessSource], c.subject,
     "Die Benachteiligung aus Gründen der Rasse oder wegen der ethnischen Herkunft ist auch bei diesem sonstigen Schuldverhältnis unzulässig.",
     c.raceEthnicOtherInadmissible, none⟩,
   ⟨"agg-19-3-housing-permissible", [housingSource], c.subject,
     "Die unterschiedliche Behandlung bei der Vermietung von Wohnraum ist zulässig.", c.housingPermissible, none⟩,
   ⟨"agg-19-4-family-excluded", [familySource], c.subject,
     "Die Vorschriften dieses Abschnitts finden auf das familien- oder erbrechtliche Schuldverhältnis keine Anwendung.",
     c.familyExcluded, none⟩,
   ⟨"agg-19-5-closeness-excluded", [closenessSource], c.subject,
     "Die Vorschriften dieses Abschnitts finden wegen des besonderen Nähe- oder Vertrauensverhältnisses keine Anwendung.",
     c.closenessExcluded, none⟩,
   ⟨"agg-19-5-small-landlord", [smallLandlordSource], c.subject,
     "Die Vermietung ist in der Regel kein Geschäft im Sinne des § 19 Abs. 1 Nr. 1.", c.smallLandlordRegularNoMass, none⟩,
   ⟨"agg-20-1-objective-reason", [objectiveSource], c.subject,
     "Eine Verletzung des Benachteiligungsverbots ist nicht gegeben.", c.objectiveReasonNoViolation, none⟩,
   ⟨"agg-20-2-pregnancy-costs", [pregnancySource], c.subject,
     "Schwangerschafts- und Mutterschaftskosten dürfen nicht zu unterschiedlichen Prämien oder Leistungen führen.",
     c.pregnancyCostsNeverDifferent, none⟩,
   ⟨"agg-20-2-insurance-risk", [insuranceRiskSource], c.subject,
     "Die unterschiedliche Behandlung bei der Versicherung ist zulässig.", c.insuranceRiskAdequatePermissible, none⟩]

/-! ## § 21 Ansprüche -/

structure Claim21 where
  claimant : String
  violation : Evidence := .unknown
  loss : Evidence := .unknown
  responsible : Evidence := .unknown
  nonPecuniary : Evidence := .unknown
  furtherImpairmentFeared : Evidence := .unknown
  deviatingAgreementInvoked : Evidence := .unknown
  monthsElapsed : Nat := 0
  preventedWithoutFault : Evidence := .unknown
  deriving Repr

def Claim21.removal (c : Claim21) : Guard := .all [
  .check "Der Benachteiligte ist bezeichnet" !c.claimant.isEmpty,
  .fact "Es liegt ein Verstoß gegen das Benachteiligungsverbot vor"
    c.violation [removalSource]]

def Claim21.injunction (c : Claim21) : Guard := .all [
  .check "Der Benachteiligte ist bezeichnet" !c.claimant.isEmpty,
  .fact "Es liegt ein Verstoß gegen das Benachteiligungsverbot vor"
    c.violation [injunctionSource],
  .fact "Weitere Beeinträchtigungen sind zu besorgen"
    c.furtherImpairmentFeared [injunctionSource]]

def Claim21.damages (c : Claim21) : Guard := .all [
  .check "Der Benachteiligte ist bezeichnet" !c.claimant.isEmpty,
  .fact "Es liegt eine Verletzung des Benachteiligungsverbots vor"
    c.violation [damagesSource],
  .fact "Dem Benachteiligten ist hierdurch ein Schaden entstanden"
    c.loss [damagesSource],
  .fact "Der Benachteiligende hat die Pflichtverletzung zu vertreten"
    c.responsible [noDamagesSource]]

def Claim21.nonpecuniaryCompensation (c : Claim21) : Guard := .all [
  .check "Der Benachteiligte ist bezeichnet" !c.claimant.isEmpty,
  .fact "Es liegt eine Verletzung des Benachteiligungsverbots vor"
    c.violation [nonpecuniarySource],
  .fact "Der Schaden ist kein Vermögensschaden"
    c.nonPecuniary [nonpecuniarySource]]

def Claim21.noInvocation (c : Claim21) : Guard := .all [
  .check "Der Benachteiligte ist bezeichnet" !c.claimant.isEmpty,
  .fact "Es liegt ein Verstoß gegen das Benachteiligungsverbot vor"
    c.violation [noInvocationSource],
  .fact "Es liegt eine vom Benachteiligungsverbot abweichende Vereinbarung vor, auf die sich der Benachteiligende beruft"
    c.deviatingAgreementInvoked [noInvocationSource]]

def Claim21.timely (c : Claim21) : Guard := .all [
  .check "Der Benachteiligte ist bezeichnet" !c.claimant.isEmpty,
  .fact "Es liegt ein Anspruch nach § 21 Abs. 1 oder Abs. 2 vor"
    c.violation [deadlineSource],
  .check "Der Anspruch ist innerhalb einer Frist von zwei Monaten geltend gemacht" (c.monthsElapsed <= 2)]

def Claim21.lateWithoutFault (c : Claim21) : Guard := .all [
  .check "Der Benachteiligte ist bezeichnet" !c.claimant.isEmpty,
  .fact "Es liegt ein Anspruch nach § 21 Abs. 1 oder Abs. 2 vor"
    c.violation [lateSource],
  .check "Die Frist von zwei Monaten ist abgelaufen" (2 < c.monthsElapsed),
  .fact "Der Benachteiligte war ohne Verschulden an der Einhaltung der Frist verhindert"
    c.preventedWithoutFault [lateSource]]

def Claim21.findings (c : Claim21) : List (Branch String) :=
  [⟨"agg-21-1-removal", [removalSource], c.claimant,
     "Der Benachteiligte kann die Beseitigung der Beeinträchtigung verlangen.", c.removal, none⟩,
   ⟨"agg-21-1-injunction", [injunctionSource], c.claimant,
     "Der Benachteiligte kann auf Unterlassung klagen.", c.injunction, none⟩,
   ⟨"agg-21-2-damages", [damagesSource, noDamagesSource], c.claimant,
     "Der Benachteiligende ist verpflichtet, den entstandenen Schaden zu ersetzen.", c.damages, none⟩,
   ⟨"agg-21-2-nonpecuniary", [nonpecuniarySource], c.claimant,
     "Der Benachteiligte kann eine angemessene Entschädigung in Geld verlangen.", c.nonpecuniaryCompensation, none⟩,
   ⟨"agg-21-4-no-invocation", [noInvocationSource], c.claimant,
     "Der Benachteiligende kann sich auf die abweichende Vereinbarung nicht berufen.", c.noInvocation, none⟩,
   ⟨"agg-21-5-timely", [deadlineSource], c.claimant,
     "Der Anspruch ist innerhalb der Frist von zwei Monaten geltend gemacht.", c.timely, none⟩,
   ⟨"agg-21-5-late-without-fault", [lateSource], c.claimant,
     "Nach Ablauf der Frist kann der Anspruch geltend gemacht werden, weil der Benachteiligte ohne Verschulden verhindert war.",
     c.lateWithoutFault, none⟩]

/-! ## § 22 Beweislast -/

structure Burden22 where
  disputeParty : String
  indiciaProven : Evidence := .unknown
  otherPartyProvesNoViolation : Evidence := .unknown
  deriving Repr

/-- Die Beweislast trifft die andere Partei, sobald die Indizien bewiesen sind;
    ob sie den Gegenbeweis führt, ist nicht Guard-Bedingung dieses Zweigs. -/
def Burden22.burdenShift (b : Burden22) : Guard := .all [
  .check "Die beweisbelastete Partei im Streitfall ist bezeichnet" !b.disputeParty.isEmpty,
  .fact "Eine Partei beweist Indizien, die eine Benachteiligung wegen eines in § 1 genannten Grundes vermuten lassen"
    b.indiciaProven [burdenSource]]

def Burden22.findings (b : Burden22) : List (Branch String) :=
  [⟨"agg-22-burden-shift", [burdenSource], b.disputeParty,
     "Die andere Partei trägt die Beweislast dafür, dass kein Verstoß gegen die Bestimmungen zum Schutz vor Benachteiligung vorgelegen hat.",
     b.burdenShift, none⟩]

namespace Examples

private def civilBase : CivilRec := {
  subject := "Schuldverhältnis S"
  ground := 3
  fieldNr5to8 := .no
  isMassTransaction := .no
  isPrivateInsurance := .no
  inCivilObligation := .no
  housingSocialStructureAim := .no
  familyOrInheritance := .no
  specialCloseness := .no
  rentedUnitsTotal := 0
  permanentRental := .no
  riskAdequateCalculation := .no
  pregnancyMaternityCosts := .no
  objectiveReason := .no }

def massCivil : CivilRec := { civilBase with subject := "Massengeschäft im Einzelhandel", ground := 2, inCivilObligation := .yes, isMassTransaction := .yes }

def insuranceCivil : CivilRec := { civilBase with subject := "Privatrechtliche Versicherung", ground := 3, inCivilObligation := .yes, isPrivateInsurance := .yes }

def raceCivil : CivilRec := { civilBase with subject := "Sonstiges Schuldverhältnis", ground := 1, inCivilObligation := .yes, fieldNr5to8 := .yes }

def housingCivil : CivilRec := { civilBase with subject := "Vermietung von Wohnraum", ground := 3, inCivilObligation := .yes, housingSocialStructureAim := .yes }

def familyCivil : CivilRec := { civilBase with subject := "Familienrechtliches Schuldverhältnis", ground := 3, inCivilObligation := .yes, familyOrInheritance := .yes }

def closenessCivil : CivilRec := { civilBase with subject := "Schuldverhältnis mit Vertrauensverhältnis", ground := 4, inCivilObligation := .yes, specialCloseness := .yes }

def smallLandlordCivil : CivilRec := { civilBase with subject := "Vermietung von 50 Wohnungen", ground := 2, inCivilObligation := .yes, rentedUnitsTotal := 50, permanentRental := .yes }

def objectiveCivil : CivilRec := { civilBase with subject := "Unterschiedliche Behandlung S", ground := 3, inCivilObligation := .yes, objectiveReason := .yes }

def pregnancyCivil : CivilRec := { civilBase with subject := "Versicherungstarif S", ground := 2, pregnancyMaternityCosts := .yes }

def riskCivil : CivilRec := { civilBase with subject := "Versicherungstarif R", ground := 4, inCivilObligation := .yes, isPrivateInsurance := .yes, riskAdequateCalculation := .yes }

theorem mass_or_insurance_inadmissible_without_exclusions :
    massCivil.massInadmissible.established ∧
    insuranceCivil.insuranceInadmissible.established ∧
    ({ massCivil with familyOrInheritance := .yes } : CivilRec).massInadmissible.established false ∧
    ({ massCivil with specialCloseness := .yes } : CivilRec).massInadmissible.established false ∧
    ({ massCivil with ground := 0 } : CivilRec).massInadmissible.established false ∧
    ({ massCivil with ground := 7 } : CivilRec).massInadmissible.established false := by decide

theorem race_ethnic_in_other_obligations_and_housing :
    raceCivil.raceEthnicOtherInadmissible.established ∧
    ({ raceCivil with ground := 2 } : CivilRec).raceEthnicOtherInadmissible.established false ∧
    ({ raceCivil with familyOrInheritance := .yes } : CivilRec).raceEthnicOtherInadmissible.established false ∧
    ({ raceCivil with specialCloseness := .yes } : CivilRec).raceEthnicOtherInadmissible.established false ∧
    ({ raceCivil with specialCloseness := .unknown } : CivilRec).raceEthnicOtherInadmissible.established = false ∧
    ({ raceCivil with specialCloseness := .unknown } : CivilRec).raceEthnicOtherInadmissible.established false = false ∧
    housingCivil.housingPermissible.established ∧
    ({ housingCivil with housingSocialStructureAim := .no } : CivilRec).housingPermissible.established false := by decide

theorem family_and_closeness_exclusions_and_small_landlord :
    familyCivil.familyExcluded.established ∧
    closenessCivil.closenessExcluded.established ∧
    smallLandlordCivil.smallLandlordRegularNoMass.established ∧
    ({ smallLandlordCivil with rentedUnitsTotal := 51 } : CivilRec).smallLandlordRegularNoMass.established false ∧
    ({ smallLandlordCivil with permanentRental := .no } : CivilRec).smallLandlordRegularNoMass.established false := by decide

theorem objective_reason_pregnancy_and_risk_adequate_insurance :
    objectiveCivil.objectiveReasonNoViolation.established ∧
    ({ objectiveCivil with ground := 1 } : CivilRec).objectiveReasonNoViolation.established false ∧
    ({ objectiveCivil with objectiveReason := .no } : CivilRec).objectiveReasonNoViolation.established false ∧
    pregnancyCivil.pregnancyCostsNeverDifferent.established ∧
    riskCivil.insuranceRiskAdequatePermissible.established ∧
    ({ riskCivil with ground := 2 } : CivilRec).insuranceRiskAdequatePermissible.established false ∧
    ({ riskCivil with ground := 6 } : CivilRec).insuranceRiskAdequatePermissible.established ∧
    ({ riskCivil with riskAdequateCalculation := .no } : CivilRec).insuranceRiskAdequatePermissible.established false ∧
    ({ riskCivil with ground := 1 } : CivilRec).insuranceRiskAdequatePermissible.established false := by decide

private def claimBase : Claim21 := {
  claimant := "Benachteiligte Person B"
  violation := .no
  loss := .no
  responsible := .no
  nonPecuniary := .no
  furtherImpairmentFeared := .no
  deviatingAgreementInvoked := .no
  monthsElapsed := 1
  preventedWithoutFault := .no }

def timelyClaim : Claim21 :=
  { claimBase with violation := .yes, loss := .yes, responsible := .yes }

def injunctionClaim : Claim21 :=
  { claimBase with violation := .yes, furtherImpairmentFeared := .yes, nonPecuniary := .yes }

def noInvocationClaim : Claim21 :=
  { claimBase with violation := .yes, deviatingAgreementInvoked := .yes }

def lateClaim : Claim21 := { claimBase with violation := .yes, loss := .yes, responsible := .yes, monthsElapsed := 3, preventedWithoutFault := .yes }

theorem timely_removal_and_damages_claims :
    timelyClaim.removal.established ∧
    timelyClaim.damages.established ∧
    timelyClaim.timely.established ∧
    ({ timelyClaim with responsible := .no } : Claim21).damages.established false ∧
    ({ timelyClaim with monthsElapsed := 3 } : Claim21).timely.established false := by decide

theorem injunction_nonpecuniary_and_no_invocation :
    injunctionClaim.injunction.established ∧
    injunctionClaim.nonpecuniaryCompensation.established ∧
    noInvocationClaim.noInvocation.established ∧
    ({ injunctionClaim with furtherImpairmentFeared := .no } : Claim21).injunction.established false ∧
    ({ injunctionClaim with nonPecuniary := .no } : Claim21).nonpecuniaryCompensation.established false ∧
    ({ noInvocationClaim with deviatingAgreementInvoked := .no } : Claim21).noInvocation.established false := by decide

theorem late_claim_only_without_fault :
    lateClaim.lateWithoutFault.established ∧
    ({ lateClaim with preventedWithoutFault := .no } : Claim21).lateWithoutFault.established false ∧
    ({ lateClaim with monthsElapsed := 2 } : Claim21).lateWithoutFault.established false := by decide

def burdenYes : Burden22 := {
  disputeParty := "Partei P"
  indiciaProven := .yes
  otherPartyProvesNoViolation := .unknown }

def burdenNo : Burden22 := { burdenYes with indiciaProven := .no }

def burdenUnknown : Burden22 := { burdenYes with indiciaProven := .unknown }

theorem burden_shift_only_on_proven_indicia :
    burdenYes.burdenShift.established ∧
    burdenNo.burdenShift.established false ∧
    burdenUnknown.burdenShift.established = false ∧
    burdenUnknown.burdenShift.established false = false := by decide

private def civilDemo (id description issue : String) (c : CivilRec) : PackageCase :=
  ⟨"agg-civil-" ++ id, description, c.findings, none, [], [issue]⟩

private def claimDemo (id description issue : String) (c : Claim21) : PackageCase :=
  ⟨"agg-civil-" ++ id, description, c.findings, none, [], [issue]⟩

private def burdenDemo (id description issue : String) (b : Burden22) : PackageCase :=
  ⟨"agg-civil-" ++ id, description, b.findings, none, [], [issue]⟩

def cases : List PackageCase := [
  civilDemo "19-mass" "Ein Massengeschäft wird ohne Ansehen der Person verweigert; Ausschlussgründe liegen nicht vor."
    "Grundcode, Schuldverhältnis und Ausschlussgründe sind festgestellt." massCivil,
  civilDemo "19-insurance" "Eine privatrechtliche Versicherung wird wegen eines in § 19 Abs. 1 genannten Grundes verweigert; Ausschlussgründe liegen nicht vor."
    "Grundcode, Schuldverhältnis und Ausschlussgründe sind festgestellt." insuranceCivil,
  civilDemo "19-race-other" "Ein sonstiges Schuldverhältnis im Sinne des § 2 Abs. 1 Nr. 5 bis 8 wird aus Gründen der Rasse oder wegen der ethnischen Herkunft verweigert."
    "Grund, Feld und Schuldverhältnis sind festgestellt." raceCivil,
  civilDemo "19-housing" "Bei der Vermietung von Wohnraum dient die unterschiedliche Behandlung ausgewogenen Siedlungsstrukturen."
    "Die Vermietung und ihr sozialstrukturelles Ziel sind festgestellt." housingCivil,
  civilDemo "19-family" "Das Schuldverhältnis ist ein familienrechtliches Schuldverhältnis."
    "Die familienrechtliche Einordnung ist festgestellt." familyCivil,
  civilDemo "19-closeness" "Die Parteien begründen ein besonderes Nähe- oder Vertrauensverhältnis."
    "Das Nähe- oder Vertrauensverhältnis ist festgestellt." closenessCivil,
  civilDemo "19-small-landlord" "Der Vermieter vermietet insgesamt 50 Wohnungen zum nicht nur vorübergehenden Gebrauch."
    "Die Zahl von 50 Wohnungen, die Dauergebrauchsüberlassung und die Regelvermutung sind festgestellt." smallLandlordCivil,
  civilDemo "20-objective" "Für eine unterschiedliche Behandlung wegen der Religion (Code 3) liegt ein sachlicher Grund vor."
    "Grundcode und sachlicher Grund sind festgestellt." objectiveCivil,
  civilDemo "20-pregnancy" "Kosten im Zusammenhang mit Schwangerschaft und Mutterschaft sollen zu unterschiedlichen Prämien führen."
    "Der Zusammenhang mit Schwangerschaft und Mutterschaft ist festgestellt." pregnancyCivil,
  civilDemo "20-insurance-risk" "Eine Versicherung behandelt wegen einer Behinderung (Code 4) unterschiedlich und beruft sich auf risikoadäquate Kalkulation."
    "Versicherung, Grundcode und Kalkulationsprinzip sind festgestellt." riskCivil,
  claimDemo "21-damages-timely" "Wegen eines festgestellten Verstoßes ist ein Schaden entstanden; der Benachteiligende hat ihn zu vertreten und der Anspruch wird nach einem Monat geltend gemacht."
    "Verstoß, Schaden, Vertretenmüssen und Frist sind festgestellt." timelyClaim,
  claimDemo "21-injunction-nonpecuniary" "Wegen eines Verstoßes sind weitere Beeinträchtigungen zu besorgen und ein Nichtvermögensschaden ist entstanden; der Anspruch wird nach einem Monat geltend gemacht."
    "Verstoß, Besorgnis weiterer Beeinträchtigungen, Nichtvermögensschaden und Frist sind festgestellt." injunctionClaim,
  claimDemo "21-no-invocation" "Der Benachteiligende beruft sich auf eine vom Benachteiligungsverbot abweichende Vereinbarung."
    "Verstoß und abweichende Vereinbarung sind festgestellt." noInvocationClaim,
  claimDemo "21-late-without-fault" "Der Anspruch wird erst nach drei Monaten geltend gemacht; die Benachteiligte war ohne Verschulden an der Frist verhindert."
    "Verstoß, Fristablauf und fehlendes Verschulden an der Verhinderung sind festgestellt." lateClaim,
  burdenDemo "22-burden-shift" "Eine Partei beweist Indizien, die eine Benachteiligung vermuten lassen."
    "Die streitige Partei und die bewiesenen Indizien sind festgestellt." burdenYes,
  burdenDemo "22-no-indicia" "Eine Partei beweist keine Indizien, die eine Benachteiligung vermuten lassen."
    "Die streitige Partei und das Fehlen bewiesener Indizien sind festgestellt." burdenNo
]

end Examples

def package : Package := ⟨"civil-non-discrimination","Zivilrechtliches Benachteiligungsverbot, zulässige unterschiedliche Behandlung, Ansprüche und Beweislast nach §§ 19–22 AGG",Examples.cases⟩

end GermanLegalLean.AGG.CivilNonDiscrimination
