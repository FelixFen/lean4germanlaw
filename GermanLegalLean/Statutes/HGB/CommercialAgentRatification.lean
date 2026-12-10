import GermanLegalLean.Statutes.HGB.CompanyRegister

namespace GermanLegalLean.HGB.CommercialAgentRatification

open BGB.Deadlines (Date)
open BGB.AvoidanceGrounds (Moment Observation)
open Std.Time

abbrev intermediarySource := "hgb.91a.1.1.intermediary"
abbrev knowledgeSource := "hgb.91a.1.1.knowledge"
abbrev noticeSource := "hgb.91a.1.1.notice"
abbrev rejectionSource := "hgb.91a.1.1.rejection"
abbrev concludingSource := "hgb.91a.2.1.concluding"

inductive Mandate where | intermediary | concluding | outsider deriving BEq, Repr
inductive Person where | principal | agent | counterparty | bystander deriving BEq, Repr

structure Review where
  assessment : CompanyRegister.Assessment
  mandate : Mandate
  agreement : Observation
  inPrincipalName : Evidence
  authorityForDeal : Evidence
  thirdKnowsDefect : Evidence
  notice : Observation
  informer : Person
  reportsConclusion : Evidence
  reportsEssentialTerms : Evidence
  promptResponsePeriodElapsed : Evidence
  rejection : Observation
  rejectionByPrincipalForThisDeal : Evidence
  rejectionRecipient : Person
  rejectionWithoutCulpableDelay : Evidence
  deriving Repr

def Review.apparentDeal (r : Review) : Guard := .all [
  r.assessment.scope intermediarySource,
  r.agreement.seen r.assessment.asOf "Abschluss des untersuchten Geschäfts" [intermediarySource],
  .fact "Der Vertreter hat im Namen des Unternehmers abgeschlossen" r.inPrincipalName [intermediarySource],
  .deny (.fact "Für gerade diesen Abschluss bestand Vertretungsmacht" r.authorityForDeal [concludingSource]),
  .deny (.fact "Der Dritte kannte beim Abschluss den Mangel der Vertretungsmacht" r.thirdKnowsDefect [knowledgeSource])]

private def sinceDeal (r : Review) (event : Observation) : Guard :=
  match r.agreement.when?, event.when? with
  | some deal, some time => .check "Die Erklärung betrifft ein bereits abgeschlossenes Geschäft" (deal.noLaterThan time)
  | _, _ => .top

def Review.qualifyingNotification (r : Review) : Guard := .all [
  r.assessment.scope noticeSource,
  r.agreement.seen r.assessment.asOf "Das Geschäft wurde abgeschlossen" [noticeSource],
  r.notice.seen r.assessment.asOf "Die Nachricht hat den Unternehmer erreicht" [noticeSource],
  sinceDeal r r.notice,
  .check "Der Handelsvertreter oder der Dritte hat den Unternehmer benachrichtigt"
    (r.informer == .agent || r.informer == .counterparty),
  .fact "Die Nachricht bezeichnet den Abschluss" r.reportsConclusion [noticeSource],
  .fact "Die Nachricht enthält den wesentlichen Inhalt desselben Geschäfts" r.reportsEssentialTerms [noticeSource]]

def Review.timelyRejection (r : Review) : Guard := .all [
  r.assessment.scope rejectionSource,
  r.agreement.seen r.assessment.asOf "Das Geschäft wurde abgeschlossen" [rejectionSource],
  r.rejection.seen r.assessment.asOf "Die Ablehnung ist zugegangen" [rejectionSource], sinceDeal r r.rejection,
  .fact "Der Unternehmer hat genau das betroffene Geschäft abgelehnt" r.rejectionByPrincipalForThisDeal [rejectionSource],
  .check "Adressat der Ablehnung ist der Dritte" (r.rejectionRecipient == .counterparty),
  .fact "Die Ablehnung erfolgte ohne schuldhaftes Zögern" r.rejectionWithoutCulpableDelay [rejectionSource]]

def Review.fiction (r : Review) : Guard := .all [r.apparentDeal,r.qualifyingNotification,
  .fact "Die nach der Benachrichtigung erforderliche unverzügliche Reaktion ist am Stichtag ausgeblieben oder verspätet"
    r.promptResponsePeriodElapsed [rejectionSource],
  .deny r.timelyRejection]

def Review.intermediaryApproved (r : Review) : Guard := .all [r.fiction,
  .check "Der Vertreter ist allein mit der Vermittlung betraut" (r.mandate == .intermediary)]

def Review.concludingApproved (r : Review) : Guard := .all [r.fiction,
  .check "Der Vertreter ist mit Abschlüssen betraut" (r.mandate == .concluding)]

def Review.protectedThird (r : Review) : Guard := .all [r.apparentDeal,
  .check "Der Handelnde ist Vermittlungs- oder Abschlussvertreter" (r.mandate != .outsider)]

end GermanLegalLean.HGB.CommercialAgentRatification
