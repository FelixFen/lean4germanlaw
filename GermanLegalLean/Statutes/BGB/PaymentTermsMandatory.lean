import GermanLegalLean.Statutes.BGB.PaymentInformationRoles
import GermanLegalLean.Statutes.BGB.ConsumerContractScope

namespace GermanLegalLean.BGB.PaymentTermsMandatory

open PaidBusinessManagement (RuleSection fact gap)
open ConsumerContractScope (RoleEvidence)
open PerformanceBreach (Occurrence)
open PaymentServiceScope (Reference)
open PaymentInformationRoles (Requirement Inquiry)
open Obligations (Datum)

abbrev mandatorySource := "bgb.675e.1.1.no-adverse-derogation-unless-law-permits"
abbrev carveoutSource := "bgb.675e.2.1.1.named-provisions-excluded-for-third-state-scope"
abbrev thirdStateSource := "bgb.675e.2.1.2.adverse-derogation-of-other-provisions-in-third-state-scope"
abbrev nonEuroSource := "bgb.675e.3.1.non-euro-agreement-on-designated-value-date-and-cash-deposit-rules"
abbrev professionalSource := "bgb.675e.4.1.non-consumer-may-change-exactly-named-provisions"
abbrev periodsSource := "bgb.675e.4.1.non-consumer-may-agree-other-periods-under-section-676b"

structure Provision where
  location : RuleSection
  paragraph : Option Nat
  sentence : Option Nat
  legallyExactScopeAfterInterpretation : Evidence := .unknown
  deriving Repr

def Provision.identified (p : Provision) (source : String) : Guard := .all [
  .check "Rechtsposition gehört zum Untertitel Zahlungsdienste" (p.location.belongs .paymentServices),
  fact source "Reichweite des geprüften Paragraphen, Absatzes oder Satzes ist sachlich eingeordnet"
    p.legallyExactScopeAfterInterpretation]

def Provision.thirdStateExclusion (p : Provision) : Bool :=
  match p.location,p.paragraph,p.sentence with
  | .payment675 's',some 1,_ | .payment675 't',some 2,_ | .payment675 'x',some 1,_ => true
  | .payment675 'y',some para,_ => 1 ≤ para && para ≤ 4
  | .payment675 'z',none,some 3 => true
  | _,_,_ => false

def Provision.concernsThirdPartyAccountAccess (p : Provision) : Bool :=
  match p.location,p.paragraph with
  | .payment675 'f',some 3 => true
  | _,_ => false

def Provision.nonEuroDerogation (p : Provision) : Bool :=
  match p.location,p.paragraph,p.sentence with
  | .payment675 't',some 1,some 3 | .payment675 't',some 2,_ => true
  | _,_,_ => false

def Provision.professionalDerogation (p : Provision) : Bool :=
  match p.location,p.paragraph,p.sentence with
  | .payment675 'd',some para,_ => 1 ≤ para && para ≤ 5
  | .payment675 'f',some 5,some 2 | .payment675 'j',some 2,_ => true
  | .payment675 'g',_,_ | .payment675 'h',_,_ | .payment675 'p',_,_ => true
  | .payment675 letter,_,_ => 'v' ≤ letter && letter ≤ 'z'
  | .payment676 none,_,_ => true
  | _,_,_ => false

def Provision.professionalNoticePeriods (p : Provision) : Bool :=
  match p.location,p.paragraph with
  | .payment676 (some 'b'),some 2 | .payment676 (some 'b'),some 4 => true
  | _,_ => false

inductive Effect where
  | excludingThisNormInWholeOrPart
  | anotherPeriod (proposedPeriod : String) (legallyDetermined : Evidence)
  deriving Repr

def Effect.excludesNorm : Effect → Bool
  | .excludingThisNormInWholeOrPart => true
  | _ => false

def Effect.isOperativePeriod (e : Effect) : Guard :=
  match e with
  | .anotherPeriod period valid => .all [
    .check "Die abweichend vereinbarte Frist für genau die bezeichnete Anzeige oder Meldung ist bestimmt" !period.isEmpty,
    fact periodsSource "Die Parteien haben den konkreten Fristinhalt rechtlich wirksam bestimmt" valid]
  | _ => .bottom

inductive Comparison where
  | receipt (statutoryAmount agreedAmount : Obligations.Datum Nat)
  | outlay (statutoryAmount agreedAmount : Obligations.Datum Nat)
  | lawfullyAssessed (disadvantagesThisUserOnThisPosition : Evidence)
  deriving Repr

def Comparison.disadvantages (r : Comparison) : Guard :=
  let compareAmounts := fun (statute agreed : Obligations.Datum Nat) (lt : Nat → Nat → Bool) =>
    statute.checked "Gesetzlich bestimmter Betrag für genau die geprüfte Position" [mandatorySource] fun current =>
      agreed.checked "Wirksam vereinbarter Betrag für genau die geprüfte Position" [mandatorySource] fun term =>
        .check "Der Vergleich ergibt konkret einen Nachteil des Zahlungsdienstnutzers" (lt current term)
  match r with
  | .receipt legal term => compareAmounts legal term (fun law agreement => agreement < law)
  | .outlay legal term => compareAmounts legal term (fun law agreement => law < agreement)
  | .lawfullyAssessed inferior => fact mandatorySource "Vereinbarte Wirkung benachteiligt den Nutzer gegenüber dem Gesetz konkret" inferior

structure Clause where
  scope : Reference
  payment : String
  id : String
  target : Provision
  effect : Effect
  agreed : Occurrence
  userRole : RoleEvidence
  validlyAgreedForThisPaymentRelationship : Evidence := .unknown
  comparedPositionsLegallyMatch : Evidence := .unknown
  comparison : Comparison
  deriving Repr

private def Clause.boundForTarget (a : Clause) (c : PaymentInformationTerritory.Context) (src : String) : Guard :=
  if a.target.concernsThirdPartyAccountAccess then
    c.boundWithVersion src (c.temporal.currentForThirdPartyAccountAccess c.payment c.asOf src)
  else c.bound src

def Clause.bound (a : Clause) (c : PaymentInformationTerritory.Context) (src : String) : Guard := .all [
  a.boundForTarget c src,c.subtitleApplies .remainingPaymentSubtitle,
  a.target.identified src,
  .check "Gegenstand, Beteiligte und konkrete Zahlungsfrage der Vereinbarung sind identifiziert"
    (a.scope == c.contract.ref && a.payment == c.payment && !a.id.isEmpty && !a.agreed.name.isEmpty),
  a.agreed.observed c.contract.asOf "Die konkrete Abrede ist zwischen Zahlungsdienstleister und Zahlungsdienstnutzer getroffen" [src],
  fact src "Die genau bezeichnete Abrede ist für dieses Zahlungsdienstverhältnis nach den sonstigen Voraussetzungen wirksam vereinbart"
    a.validlyAgreedForThisPaymentRelationship]

def Clause.adverse (a : Clause) (c : PaymentInformationTerritory.Context) : Guard := .all [
  a.bound c mandatorySource,
  fact mandatorySource "Verglichen werden sachlich die betreffende gesetzliche Position und der konkret vereinbarte Effekt"
    a.comparedPositionsLegallyMatch,
  a.comparison.disadvantages]

def Clause.territoryExcludesRule (a : Clause) (c : PaymentInformationTerritory.Context) : Guard := .all [
  a.boundForTarget c carveoutSource,c.subtitleApplies .remainingPaymentSubtitle,a.target.identified carveoutSource,
  .check "Geprüfte Rechtsfolge betrifft den genau bezeichneten Zahlungsdienstvertrag und seine Komponente"
    (a.scope == c.contract.ref && a.payment == c.payment),
  c.thirdStateScope,
  .check "Die konkret betreffende Position steht in der Ausschlussliste des § 675e Abs. 2 Nr. 1"
    a.target.thirdStateExclusion]

def Clause.thirdStateAllowsDerogation (a : Clause) (c : PaymentInformationTerritory.Context) : Guard := .all [
  a.bound c thirdStateSource,c.thirdStateScope,
  .check "Die abweichende Klausel betrifft eine im Drittstaatenabschnitt grundsätzlich weiter anwendbare Vorschrift"
    !a.target.thirdStateExclusion]

def Clause.nonEuroAllowsDerogation (a : Clause) (c : PaymentInformationTerritory.Context) : Guard := .all [
  a.bound c nonEuroSource,
  .check "Vereinbarung betrifft einen der ausdrücklich genannten Regelungsteile des § 675t in ganz oder teilweise abbedungener Reichweite"
    (a.target.nonEuroDerogation && a.effect.excludesNorm),
  match c.territory with
  | .transaction t => .all [t.bound c.contract.ref c.payment nonEuroSource,t.currency.notEuro nonEuroSource]
  | .disputed => fact nonEuroSource "Währung des konkreten Zahlungsvorgangs ist streitig" .disputed
  | _ => gap nonEuroSource "Belegte Währung des konkret von der Abrede erfassten Zahlungsvorgangs"]

def Clause.userIsNotConsumer (a : Clause) (c : PaymentInformationTerritory.Context) : Guard :=
  .deny (a.userRole.guard a.scope.user a.agreed.name a.agreed.atTime c.contract.asOf true)

def Clause.professionalCanExcludeNorm (a : Clause) (c : PaymentInformationTerritory.Context) : Guard := .all [
  a.bound c professionalSource,a.userIsNotConsumer c,
  .check "Einbehaltene Abweichung betrifft genau eine nach § 675e Abs. 4 abdingbare Vorschrift"
    (a.effect.excludesNorm && a.target.professionalDerogation)]

def Clause.professionalCanChangePeriod (a : Clause) (c : PaymentInformationTerritory.Context) : Guard := .all [
  a.bound c periodsSource,a.userIsNotConsumer c,
  .check "Die konkreten anderen Fristen ersetzen § 676b Abs. 2 oder 4 für genau diese Rechtsposition"
    a.target.professionalNoticePeriods,
  a.effect.isOperativePeriod]

structure StatutoryAuthorization where
  scope : Reference
  clause : String
  authorizesAct : String
  appliesToThisSpecificDeparture : Evidence := .unknown
  deriving Repr

inductive OtherPermission where
  | noOtherAfterReview (absenceConfirmed : Evidence)
  | permission (permission : StatutoryAuthorization)
  | unknown | disputed
  deriving Repr

def OtherPermission.allows (p : OtherPermission) (a : Clause) : Guard :=
  match p with
  | .noOtherAfterReview known => fact mandatorySource "Eine andere gesetzliche Ermächtigung für die Abweichung ist vorhanden"
      (absentEvidence known)
  | .permission assessed =>
    if assessed.scope != a.scope || assessed.clause != a.id then
      gap mandatorySource "Andere gesetzliche Ermächtigung für genau die geprüfte Abrede"
    else .all [
      .check "Konkrete andere gesetzliche Ermächtigung ist bezeichnet" !assessed.authorizesAct.isEmpty,
      fact mandatorySource "Die benannte gesetzliche Vorschrift gestattet gerade diesen konkreten abweichenden Effekt"
        assessed.appliesToThisSpecificDeparture]
  | .unknown => gap mandatorySource "Weitere gesetzliche Ermächtigung für genau diese Abweichung"
  | .disputed => fact mandatorySource "Rechtsgrund einer weitergehenden Abweichungsbefugnis ist streitig" .disputed

def Clause.permittedReasons (a : Clause) (c : PaymentInformationTerritory.Context) (p : OtherPermission) : Guard := .any [
  a.thirdStateAllowsDerogation c,a.nonEuroAllowsDerogation c,
  a.professionalCanExcludeNorm c,a.professionalCanChangePeriod c,p.allows a]

def Clause.prohibited (a : Clause) (c : PaymentInformationTerritory.Context) (p : OtherPermission) : Guard := .all [
  a.adverse c,.deny (a.territoryExcludesRule c),.deny (a.permittedReasons c p)]

def Clause.permittedDespiteDisadvantage (a : Clause) (c : PaymentInformationTerritory.Context) (p : OtherPermission) : Guard := .all [
  a.adverse c,.deny (a.territoryExcludesRule c),a.permittedReasons c p]

structure InformationDeparture where
  provision : Clause
  requirement : String
  coversPreciselyThisInformationObligation : Evidence := .unknown
  otherPermission : OtherPermission
  deriving Repr

def InformationDeparture.excludes (a : InformationDeparture) (r : Requirement) (q : Inquiry) : Guard :=
  if a.requirement != r.identifier || a.provision.scope != r.scope then
    gap professionalSource "Geprüfte Vereinbarung zur Abbedingung genau dieser Informationspflicht"
  else .all [
    .check "Abbedungene Regel ist die konkrete Pflicht aus § 675d Abs. 1 oder 2"
      (match a.provision.target.location,a.provision.target.paragraph with
        | .payment675 'd',some paragraph => paragraph == (if q.role == .ordinary then 1 else 2)
        | _,_ => false),
    fact professionalSource "Vereinbarung betrifft eine konkrete Pflichtposition und hebt sie in diesem Umfang auf"
      a.coversPreciselyThisInformationObligation,
    .check "Vereinbarung erfasst ausdrücklich die Nichtanwendung dieser Vorschrift" a.provision.effect.excludesNorm,
    a.provision.permittedDespiteDisadvantage q.ctx a.otherPermission]

def informationOwedWithDeparture (r : Requirement) (q : Inquiry) (a : Datum (Option InformationDeparture)) : Guard := .all [
  r.owed q,
  .deny (a.checked "Vereinbarte Abbedingung genau der betroffenen Informationspflicht" [professionalSource] fun
    | none => fact professionalSource "Die Informationspflicht ist im konkreten Fall wirksam abbedungen" .no
    | some departure => departure.excludes r q)]

end GermanLegalLean.BGB.PaymentTermsMandatory
