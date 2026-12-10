import GermanLegalLean.Statutes.HGB.CompanyRegister

namespace GermanLegalLean.HGB.CommercialAgentExtraordinaryTermination

open BGB.Deadlines (Date)
open BGB.AvoidanceGrounds (Moment Observation)
open Std.Time

abbrev immediateSource := "hgb.89a.1.1.immediate"
abbrev mandatorySource := "hgb.89a.1.2.mandatory"
abbrev lossSource := "hgb.89a.2.1.loss"

inductive Party where | principal | agent | stranger deriving BEq, Repr

structure Review where
  assessment : CompanyRegister.Assessment
  qualifyingContract : Evidence
  terminating : Party
  essentialCircumstance : Evidence
  continuationUnreasonableAfterBalancing : Evidence
  remedialStepSatisfiedOrDispensable : Evidence
  timelyExercise : Evidence
  restrictiveAgreement : Evidence
  effectiveDeclaration : Observation
  otherPartyConductCausedTermination : Evidence
  otherPartyResponsible : Evidence
  lossFromEarlyEnd : Evidence
  deriving Repr

def Review.scope (r : Review) : Guard := .all [
  r.assessment.scope immediateSource,
  .fact "Ein Handelsvertretervertrag besteht im maßgeblichen Zeitpunkt" r.qualifyingContract [immediateSource],
  .check "Die Erklärung stammt vom Unternehmer oder Handelsvertreter" (r.terminating != .stranger)]

def Review.mayTerminateWithoutNotice (r : Review) : Guard := .all [
  r.scope,
  .fact "Ein konkreter Umstand von erheblichem Gewicht liegt vor" r.essentialCircumstance [immediateSource],
  .fact "Unter Abwägung beider Interessen ist die Fortsetzung bis zum regulären Ende unzumutbar"
    r.continuationUnreasonableAfterBalancing [immediateSource],
  .fact "Eine erforderliche Abmahnung oder Abhilfe ist erfolgt oder nach den Umständen entbehrlich"
    r.remedialStepSatisfiedOrDispensable [immediateSource],
  .fact "Das Kündigungsrecht wird nach den Umständen rechtzeitig ausgeübt" r.timelyExercise [immediateSource]]

def Review.restrictionIneffective (r : Review) : Guard := .all [
  r.scope,
  .fact "Die Abrede schließt das außerordentliche Kündigungsrecht aus oder erschwert es"
    r.restrictiveAgreement [mandatorySource]]

def Review.terminationLossPayable (r : Review) : Guard := .all [
  r.mayTerminateWithoutNotice,
  r.effectiveDeclaration.seen r.assessment.asOf "Die Kündigung ist dem anderen Teil wirksam zugegangen" [lossSource],
  .fact "Das konkrete Verhalten des Kündigungsgegners hat die Kündigung veranlasst"
    r.otherPartyConductCausedTermination [lossSource],
  .fact "Der Kündigungsgegner hat das Verhalten zu vertreten" r.otherPartyResponsible [lossSource],
  .fact "Ein der Aufhebung zurechenbarer Schaden ist entstanden" r.lossFromEarlyEnd [lossSource]]

end GermanLegalLean.HGB.CommercialAgentExtraordinaryTermination
