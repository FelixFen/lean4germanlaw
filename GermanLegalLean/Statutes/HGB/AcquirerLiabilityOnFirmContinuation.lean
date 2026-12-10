import GermanLegalLean.Statutes.HGB.CommercialRegisterPublicity

namespace GermanLegalLean.HGB.AcquirerLiabilityOnFirmContinuation

open BGB.AvoidanceGrounds (Moment Observation)
open CompanyRegister (Assessment)
open CommercialRegisterPublicity (RegisterEvidence)

abbrev liabilitySource := "hgb.25.1.1.acquirer-liability-for-business-debts"
abbrev claimsSource := "hgb.25.1.2.deemed-transfer-of-business-receivables"
abbrev agreementSource := "hgb.25.2.1.agreement-opposable-through-register-or-notice"
abbrev specialSource := "hgb.25.3.1.special-undertaking-without-firm-continuation"

inductive SaleContext where
  | outsideOpenedInsolvency | insolvencyAdministrator | debtorInSelfAdministration | unresolved
  deriving Repr

def SaleContext.debtRuleApplicable (context : SaleContext) : Guard :=
  match context with
  | .outsideOpenedInsolvency => .top
  | .insolvencyAdministrator =>
    .fact "Die gesetzliche Erwerberhaftung gilt beim Verkauf aus der Insolvenzmasse durch den Verwalter" .no [liabilitySource]
  | .debtorInSelfAdministration =>
    .fact "Die gesetzliche Erwerberhaftung gilt beim Verkauf aus der Insolvenzmasse in Eigenverwaltung" .no [liabilitySource]
  | .unresolved =>
    .fact "Das Handelsgeschäft wurde außerhalb eines eröffneten Insolvenzverfahrens erworben" .unknown [liabilitySource]

structure BusinessTakeover where
  assessment : Assessment
  business : String
  oldHolder : String
  newHolder : String
  oldFirm : String
  nameAfterTakeover : String
  commercialBusiness : Evidence := .unknown
  acquiredInterVivos : Evidence := .unknown
  continuedOperatingCore : Evidence := .unknown
  takeoverAt : Observation := .unknown
  previousNameUsedAsFirm : Evidence := .unknown
  publicContinuityOfFirm : Evidence := .unknown
  saleContext : SaleContext := .unresolved
  deriving Repr

def BusinessTakeover.acquisition (a : BusinessTakeover) (source : String) : Guard := .all [
  a.assessment.scope source,
  .check "Das erworbene Handelsgeschäft und beide verschiedenen Inhaber sind bezeichnet"
    (!a.business.isEmpty && !a.oldHolder.isEmpty && !a.newHolder.isEmpty && a.oldHolder != a.newHolder),
  .fact "Der übernommene Betrieb war ein Handelsgeschäft" a.commercialBusiness [source],
  .fact "Der Inhaberwechsel erfolgte unter Lebenden" a.acquiredInterVivos [source],
  a.takeoverAt.seen a.assessment.asOf "Der Erwerber hat das Handelsgeschäft übernommen" [source]]

def BusinessTakeover.continuesFirm (a : BusinessTakeover) (source : String) : Guard := .all [
  .check "Bisherige Firma und verwendete Bezeichnung sind bestimmt"
    (!a.oldFirm.isEmpty && !a.nameAfterTakeover.isEmpty),
  .fact "Die Bezeichnung wird tatsächlich firmenmäßig verwendet" a.previousNameUsedAsFirm [source],
  .fact "Die Verkehrskreise erkennen in der Firmenführung die Kontinuität der bisherigen Firma"
    a.publicContinuityOfFirm [source]]

def BusinessTakeover.continuesForLiability (a : BusinessTakeover) : Guard := .all [
  a.acquisition liabilitySource,
  .fact "Der Betrieb wird in seinem wesentlichen Bestand tatsächlich fortgeführt" a.continuedOperatingCore [liabilitySource],
  a.continuesFirm liabilitySource,
  a.saleContext.debtRuleApplicable]

inductive ObligationDirection where
  | owedByFormerHolder | owedToFormerHolder
  deriving BEq, Repr

structure BusinessObligation where
  id : String
  business : String
  formerHolder : String
  counterparty : String
  direction : ObligationDirection
  arose : Observation
  aroseInBusinessOperation : Evidence := .unknown
  deriving Repr

def BusinessObligation.legacy (o : BusinessObligation) (a : BusinessTakeover)
    (direction : ObligationDirection) (source : String) : Guard := .all [
  .check "Altverbindlichkeit oder Forderung ist genau dem erworbenen Betrieb und seinem Vorinhaber zugeordnet"
    (!o.id.isEmpty && !o.counterparty.isEmpty && o.business == a.business &&
      o.formerHolder == a.oldHolder && o.direction == direction),
  .fact "Die Forderung oder Verbindlichkeit ist im Betrieb dieses Geschäfts begründet" o.aroseInBusinessOperation [source],
  match a.takeoverAt.when? with
  | some acquired => o.arose.seen acquired "Die Forderung oder Verbindlichkeit bestand beim Betriebsübergang dem Grunde nach" [source]
  | none => .fact "Zeitverhältnis zwischen Anspruchsbegründung und Übergang des Betriebs" .unknown [source]]

structure PartyNotification where
  agreementId : String
  sender : String
  recipient : String
  received : Observation
  contentsMatch : Evidence := .unknown
  communicatedInTime : Evidence := .unknown
  deriving Repr

structure RegisteredAgreement where
  register : RegisterEvidence
  withinAppropriatePeriod : Evidence := .unknown
  deriving Repr

def RegisteredAgreement.discloses (p : RegisteredAgreement) (id holder : String) (asOf : Moment)
    (source : String) : Guard := .all [
  .check "Veröffentlichung und Eintragung betreffen genau die Erklärung des richtigen Inhabers"
    (p.register.facts.factId == id && p.register.facts.partyInWhoseAffairs == holder &&
      p.register.facts.transactionTime.noLaterThan asOf),
  p.register.correctlyDisclosed source,
  .fact "Eintragung und Bekanntmachung stehen im angemessenen zeitlichen Zusammenhang"
    p.withinAppropriatePeriod [source]]

def PartyNotification.deliveredFor (n : PartyNotification) (id recipient : String) (asOf : Moment)
    (source : String) : Guard := .all [
  .check "Die Mitteilung betrifft genau die Erklärung und den betroffenen Dritten"
    (n.agreementId == id && n.recipient == recipient),
  .fact "Die Mitteilung gibt den einschlägigen Inhalt zutreffend wieder" n.contentsMatch [source],
  n.received.seen asOf "Der Dritte hat die Mitteilung erhalten" [source],
  .fact "Die Mitteilung erfolgte im maßgeblichen zeitlichen Zusammenhang" n.communicatedInTime [source]]

structure ContraryAgreement where
  id : String
  business : String
  seller : String
  buyer : String
  coversObligation : Evidence := .unknown
  legallyAgreed : Evidence := .unknown
  registerEntry : Option RegisteredAgreement := none
  directNotice : Option PartyNotification := none
  deriving Repr

def ContraryAgreement.registeredAndPublished (c : ContraryAgreement) (a : BusinessTakeover) : Guard :=
  match c.registerEntry with
  | none => .bottom
  | some proof => proof.discloses c.id a.newHolder a.assessment.asOf agreementSource

def ContraryAgreement.individuallyCommunicated (c : ContraryAgreement)
    (a : BusinessTakeover) (o : BusinessObligation) : Guard :=
  match c.directNotice with
  | none => .bottom
  | some notice => .all [
    .check "Die Mitteilung stammt vom Veräußerer oder Erwerber"
      (notice.sender == a.oldHolder || notice.sender == a.newHolder),
    notice.deliveredFor c.id o.counterparty a.assessment.asOf agreementSource]

def ContraryAgreement.effectiveAgainst (c : ContraryAgreement)
    (a : BusinessTakeover) (o : BusinessObligation) : Guard := .all [
  .check "Das vereinbarte Abweichen betrifft die Parteien dieses Geschäftsübergangs"
    (!c.id.isEmpty && c.business == a.business && c.seller == a.oldHolder && c.buyer == a.newHolder),
  .fact "Eine abweichende Vereinbarung wurde wirksam getroffen" c.legallyAgreed [agreementSource],
  .fact "Der Inhalt der Vereinbarung erfasst genau die geprüfte Verbindlichkeit oder Forderung"
    c.coversObligation [agreementSource],
  .any [c.registeredAndPublished a, c.individuallyCommunicated a o]]

inductive AgreementEvidence where
  | noAgreement
  | agreement (value : ContraryAgreement)
  | unresolved
  deriving Repr

def AgreementEvidence.effectiveAgainst (e : AgreementEvidence)
    (a : BusinessTakeover) (o : BusinessObligation) : Guard :=
  match e with
  | .noAgreement => .bottom
  | .agreement terms => terms.effectiveAgainst a o
  | .unresolved => .fact "Ob eine wirksame abweichende Vereinbarung besteht, bleibt offen" .unknown [agreementSource]

structure ContinuationConsent where
  consentingParty : String
  business : String
  previousFirm : String
  acquirer : String
  holderOrAuthorisedHeirs : Evidence := .unknown
  permissionForSameFirm : Evidence := .unknown
  effectiveAt : Observation := .unknown
  deriving Repr

def ContinuationConsent.binds (c : ContinuationConsent) (a : BusinessTakeover) : Guard := .all [
  .check "Die Einwilligung ist dem geprüften Handelsgeschäft und Erwerber zugeordnet"
    (!c.consentingParty.isEmpty && c.business == a.business && c.previousFirm == a.oldFirm && c.acquirer == a.newHolder),
  .fact "Die Erklärung stammt vom bisherigen Inhaber oder verfügungsbefugten Erben"
    c.holderOrAuthorisedHeirs [claimsSource],
  .fact "Die Einwilligung betrifft die konkrete Firmenfortführung" c.permissionForSameFirm [claimsSource],
  c.effectiveAt.seen a.assessment.asOf "Die Einwilligung zur Firmenfortführung ist wirksam" [claimsSource]]

def liableFor (a : BusinessTakeover) (o : BusinessObligation) (agreement : AgreementEvidence) : Guard := .all [
  a.continuesForLiability,
  o.legacy a .owedByFormerHolder liabilitySource,
  .deny (agreement.effectiveAgainst a o)]

def deemedTransferredToAcquirer (a : BusinessTakeover) (o : BusinessObligation)
    (consent : ContinuationConsent) (agreement : AgreementEvidence) : Guard := .all [
  a.acquisition claimsSource, a.continuesFirm claimsSource,
  .fact "Der Betrieb wird in seinem wesentlichen Bestand tatsächlich fortgeführt" a.continuedOperatingCore [claimsSource],
  o.legacy a .owedToFormerHolder claimsSource,
  consent.binds a,
  .deny (agreement.effectiveAgainst a o)]

inductive SpecialUndertaking where
  | otherBindingGround (appliesToThisDebt : Evidence)
  | announcedAssumption (announcedBy obligationId : String) (tradeCustomary : Evidence) (published : Observation)
  | absent | unresolved
  deriving Repr

def SpecialUndertaking.applies (u : SpecialUndertaking)
    (a : BusinessTakeover) (o : BusinessObligation) : Guard :=
  match u with
  | .otherBindingGround appliesToThisDebt =>
    .fact "Es besteht ein besonderer Verpflichtungsgrund für gerade diese Verbindlichkeit"
      appliesToThisDebt [specialSource]
  | .announcedAssumption announcingParty id customary published => .all [
    .check "Der Erwerber hat die Übernahme genau dieser Verbindlichkeit bekannt gemacht"
      (announcingParty == a.newHolder && id == o.id),
    .fact "Die Bekanntmachung erfolgt in handelsüblicher Weise" customary [specialSource],
    published.seen a.assessment.asOf "Die Übernahme der Verbindlichkeit wurde bekannt gemacht" [specialSource]]
  | .absent => .bottom
  | .unresolved => .fact "Besonderer Verpflichtungsgrund" .unknown [specialSource]

def liableWithoutFirmContinuation (a : BusinessTakeover)
    (o : BusinessObligation) (u : SpecialUndertaking) : Guard := .all [
  a.acquisition specialSource,
  .deny (a.continuesFirm specialSource),
  o.legacy a .owedByFormerHolder specialSource,
  u.applies a o]

end GermanLegalLean.HGB.AcquirerLiabilityOnFirmContinuation
