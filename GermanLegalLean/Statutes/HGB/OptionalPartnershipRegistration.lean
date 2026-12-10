import GermanLegalLean.Statutes.HGB.GeneralPartnershipRegistration

namespace GermanLegalLean.HGB.OptionalPartnershipRegistration

open BGB.AvoidanceGrounds (Moment Observation)

abbrev businessSource := "hgb.107.1.1.small-trade-or-own-asset-management"
abbrev professionSource := "hgb.107.1.2.joint-professional-activity-if-permitted"
abbrev electionSource := "hgb.107.2.1.optional-ohg-registration"
abbrev onlyStatusChangeSource := "hgb.107.2.2.continuation-as-gbr-requires-status-change"
abbrev exitSource := "hgb.107.3.1.register-continuation-unless-commercial-business"
abbrev procedureSource := "hgb.107.3.2.corresponding-status-change-procedure"

structure Review where
  company : GeneralPartnership.Company
  solelyManagesOwnAssets : Evidence
  jointLiberalProfession : Evidence
  applicableProfessionalLawPermits : Evidence
  deriving Repr

def Review.smallTrade (r : Review) : Guard := .all [
  r.company.business.scope businessSource,
  .fact "Der Gesellschaftszweck ist auf einen Gewerbebetrieb gerichtet" r.company.purposeIsTrade [businessSource],
  .deny (r.company.business.commercialOrganisation businessSource)]

def Review.smallTradeOrAssetManagement (r : Review) : Guard := .all [
  r.company.constituted,
  .any [
    r.smallTrade,
    .fact "Die Gesellschaft verwaltet ausschließlich eigenes Vermögen" r.solelyManagesOwnAssets [businessSource]]]

def Review.professionalEligibility (r : Review) : Guard := .all [
  r.company.constituted,
  .fact "Gesellschaftszweck ist die gemeinsame Ausübung Freier Berufe durch die Gesellschafter"
    r.jointLiberalProfession [professionSource],
  .fact "Das auf die gemeinsame Berufsausübung anwendbare Berufsrecht erlaubt die Eintragung"
    r.applicableProfessionalLawPermits [professionSource]]

def Review.mayElectRegistration (r : Review) : Guard := .all [
  .any [r.smallTradeOrAssetManagement, r.professionalEligibility],
  .deny r.company.byCommercialPurpose]

def Review.ohgBySmallTradeOrAssets (r : Review) : Guard := .all [
  r.smallTradeOrAssetManagement, r.company.registered businessSource]

def Review.ohgByProfession (r : Review) : Guard := .all [
  r.professionalEligibility, r.company.registered professionSource]

def Review.withEligibility (r : Review) (registration : GeneralPartnershipRegistration.Review) :
    GeneralPartnershipRegistration.Review :=
  let eligible := r.mayElectRegistration
  let evidence := if eligible.established then Evidence.yes
    else if eligible.established false then Evidence.no else Evidence.unknown
  { registration with company := { r.company with qualifyingBasisUnder107 := evidence } }

def Review.optionalDirectApplication (r : Review) (registration : GeneralPartnershipRegistration.Review)
    (a : GeneralPartnershipRegistration.DirectApplication) : Guard :=
  .all [r.mayElectRegistration, a.complete (r.withEligibility registration)]

def Review.optionalStatusApplication (r : Review) (registration : GeneralPartnershipRegistration.Review)
    (a : GeneralPartnershipRegistration.StatusTransfer) : Guard :=
  .all [r.mayElectRegistration, a.readyInOrdinaryCase (r.withEligibility registration)]

inductive ContinuationRoute where
  | statusChange | simpleRemoval | unresolved
  deriving Repr

def Review.mustUseStatusChange (r : Review) : Guard := .all [
  r.company.constituted,
  r.company.registered onlyStatusChangeSource]

structure ExitReview where
  review : Review
  route : ContinuationRoute
  currentCommercialTrade : Evidence
  applicationAtCommercialCourt : Evidence
  applicationReceived : Observation
  notationForGbrAt : Observation
  otherCourt : String
  competentCivilRegisterCourt : String
  referredToCivilCourt : Observation
  deriving Repr

def ExitReview.originMayRecord (x : ExitReview) : Guard := .all [
  x.review.mustUseStatusChange,
  match x.route with
  | .statusChange => .top
  | .simpleRemoval => .bottom
  | .unresolved => .fact "Die Fortsetzung als GbR wird im Wege eines Statuswechsels beantragt" .unknown [exitSource],
  .fact "Die Anmeldung für die Fortsetzung derselben Gesellschaft als GbR liegt dem Handelsregistergericht vor"
    x.applicationAtCommercialCourt [exitSource],
  x.applicationReceived.seen x.review.company.business.atTime "Der Antrag liegt dem Ausgangsgericht vor" [exitSource],
  .deny (.fact "Die OHG betreibt im maßgeblichen Zeitpunkt ein Handelsgewerbe nach § 1 Abs. 2 HGB"
    x.currentCommercialTrade [exitSource])]

def ExitReview.refersToCivilCourt (x : ExitReview) : Guard := .all [
  x.originMayRecord,
  .check "Die Abgabe erfolgt an das zuständige Gesellschaftsregistergericht"
    (!x.competentCivilRegisterCourt.isEmpty && x.otherCourt == x.competentCivilRegisterCourt),
  x.notationForGbrAt.seen x.review.company.business.atTime "Die Fortsetzung als GbR ist im Ausgangsregister eingetragen"
    [procedureSource],
  x.referredToCivilCourt.seen x.review.company.business.atTime "Das Verfahren wurde an das Gesellschaftsregistergericht abgegeben"
    [procedureSource],
  GeneralPartnershipRegistration.ordered x.applicationReceived x.notationForGbrAt procedureSource,
  GeneralPartnershipRegistration.ordered x.notationForGbrAt x.referredToCivilCourt procedureSource]

def ExitReview.conditionNotationComplies (x : ExitReview) (civilEntry : Observation)
    (conditionalMarker : Evidence) : Guard := .all [
  x.refersToCivilCourt,
  civilEntry.seen x.review.company.business.atTime "Die Gesellschaft wurde im Gesellschaftsregister eingetragen" [procedureSource],
  GeneralPartnershipRegistration.ordered x.referredToCivilCourt civilEntry procedureSource,
  match x.notationForGbrAt.when?, civilEntry.when? with
  | some origin, some destination => .any [
    .check "Beide Eintragungen erfolgten am selben Tag" (origin.day == destination.day),
    .fact "Der Ausgangsvermerk stellt die Wirksamkeit unter die Eintragung im Gesellschaftsregister"
      conditionalMarker [procedureSource]]
  | _, _ => .fact "Die Tage der Eintragungen sind ungeklärt" .unknown [procedureSource]]

def ExitReview.recordedCivilEntryDate (x : ExitReview) (civilEntry : Observation)
    (recordedDay : Moment) (updatedAt : Observation) : Guard := .all [
  x.refersToCivilCourt,
  civilEntry.seen x.review.company.business.atTime "Die Eintragung im Gesellschaftsregister ist erfolgt" [procedureSource],
  updatedAt.seen x.review.company.business.atTime "Das Handelsregister hat den Tag der neuen Eintragung nachgetragen" [procedureSource],
  GeneralPartnershipRegistration.ordered x.referredToCivilCourt civilEntry procedureSource,
  GeneralPartnershipRegistration.ordered civilEntry updatedAt procedureSource,
  match civilEntry.when? with
  | some entered => .check "Der Nachtrag nennt das richtige Eintragungsdatum im Gesellschaftsregister"
      (entered.day == recordedDay.day)
  | none => .fact "Datum der Eintragung im Gesellschaftsregister ist ungeklärt" .unknown [procedureSource]]

def ExitReview.removeNotationRequired (x : ExitReview) (withdrawn finalRefusal : Observation) : Guard := .all [
  x.notationForGbrAt.seen x.review.company.business.atTime "Der Vermerk im Handelsregister besteht" [procedureSource],
  .any [
    .all [
      withdrawn.seen x.review.company.business.atTime "Der betreffende Antrag wurde zurückgenommen" [procedureSource],
      GeneralPartnershipRegistration.ordered x.applicationReceived withdrawn procedureSource],
    .all [
      x.refersToCivilCourt,
      finalRefusal.seen x.review.company.business.atTime "Die Eintragung im Gesellschaftsregister wurde rechtskräftig abgelehnt"
        [procedureSource],
      GeneralPartnershipRegistration.ordered x.referredToCivilCourt finalRefusal procedureSource]]]

end GermanLegalLean.HGB.OptionalPartnershipRegistration
