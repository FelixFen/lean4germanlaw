import GermanLegalLean.Statutes.BGB.MarriageContracts
import GermanLegalLean.Statutes.BGB.Capacity

namespace GermanLegalLean.BGB.MarriageContractCare

open FamilySupport MarriageContracts
open KinshipAndParentage (Event)
open PerformanceBreach (Record)

abbrev requiredConsentSource := "bgb.1411.1.1.own-marriage-contract-needs-consent-under-reservation"
abbrev consentApprovalSource := "bgb.1411.1.2.court-approval-of-consent-for-listed-changes"
abbrev capableBarSource := "bgb.1411.1.3.caretaker-cannot-conclude-for-capable-spouse"
abbrev incapableAgentSource := "bgb.1411.2.1.caretaker-concludes-for-incapable-spouse"
abbrev communityBarSource := "bgb.1411.2.1.caretaker-cannot-create-or-end-community-for-incapable-spouse"
abbrev contractApprovalSource := "bgb.1411.2.2.court-approval-of-contract-concluded-by-caretaker"

structure Appointment where
  contract : String
  spouse : String
  caretaker : String
  order : String
  inEffectAtConclusionForThisMatter : Evidence := .unknown
  noRepresentativeConflictInThisMatter : Evidence := .unknown
  deriving Repr

def Appointment.covers (a : Appointment) (c : Contract) (spouse source : String) : Guard := .all [
  .check "Bestellung, Betreuer und betroffener Ehegatte sind für dieses Geschäft identifiziert"
    (a.contract == c.id && a.spouse == spouse && c.marriage.contains spouse &&
      !a.caretaker.isEmpty && a.caretaker != spouse && !a.order.isEmpty),
  fact source "Die Bestellung gilt bei Abschluss im Aufgabenkreis dieser konkreten Ehevertragsangelegenheit"
    a.inEffectAtConclusionForThisMatter,
  fact source "Für dieses Geschäft steht dem Betreuer kein rechtlicher Interessenkonflikt entgegen"
    a.noRepresentativeConflictInThisMatter]

inductive Reservation where
  | noApplicable (complete : Evidence)
  | ordered (contract appointment order : String) (inForceInThisMatterAtConclusion : Evidence)
  | unknown | disputed
  deriving Repr

def Reservation.required (r : Reservation) (c : Contract) (a : Appointment) : Guard :=
  match r with
  | .noApplicable .yes => .bottom
  | .noApplicable .disputed | .disputed =>
    fact requiredConsentSource "Der einschlägige Einwilligungsvorbehalt ist streitig" .disputed
  | .ordered contract appointment order covered =>
    if contract == c.id && appointment == a.order && !order.isEmpty then
      fact requiredConsentSource "Der Einwilligungsvorbehalt ist zum Vertragsabschluss für diese Ehevertragsangelegenheit angeordnet" covered
    else gap requiredConsentSource "Der Vorbehalt ist für diese Angelegenheit und diese zuständige Betreuung bezeichnet"
  | _ => gap requiredConsentSource "Die gerichtliche Akte zum einschlägigen Einwilligungsvorbehalt ist festgestellt"

structure Consent where
  contract : String
  spouse : String
  caretaker : String
  id : String
  given : Event
  legallyEffectiveForThisAgreement : Evidence := .unknown
  deriving Repr

def Consent.covers (e : Consent) (a : Appointment) (c : Contract) (byTime : Tick) : Guard := .all [
  .check "Wirksame Zustimmung soll gerade diesen Ehevertrag und den richtigen Betreuer betreffen"
    (e.contract == c.id && e.spouse == a.spouse && e.caretaker == a.caretaker && !e.id.isEmpty),
  e.given.byCutoff requiredConsentSource "Zustimmung ist als eigener Vorgang zeitlich festgestellt" byTime,
  fact requiredConsentSource "Die konkret bezeichnete Zustimmung erfasst den geschlossenen Vertrag im geprüften Umfang"
    e.legallyEffectiveForThisAgreement]

inductive ApprovalPurpose where
  | guardianConsent (consent : String)
  | representedConclusion
  deriving BEq, Repr

structure CourtApproval where
  contract : String
  spouse : String
  caretaker : String
  registration : String
  purpose : ApprovalPurpose
  operative : Event
  operativeTowardsOtherParty : Event
  validForThisPreciselyIdentifiedMatter : Evidence := .unknown
  deriving Repr

def CourtApproval.covers (p : CourtApproval) (a : Appointment) (c : Contract) (kind : ApprovalPurpose)
    (byTime : Tick) (source : String) : Guard := .all [
  .check "Gerichtliche Genehmigung erfasst genau dieses Geschäft, die bezeichnete Person und den richtigen Zustimmungsgegenstand"
    (p.contract == c.id && p.spouse == a.spouse && p.caretaker == a.caretaker && p.purpose == kind && !p.registration.isEmpty),
  p.operative.byCutoff source "Gerichtliche Genehmigung ist gegenüber dem Betreuer wirksam geworden" byTime,
  p.operativeTowardsOtherParty.byCutoff source "Die Genehmigung entfaltet die rechtlich erforderliche Wirkung gegenüber dem anderen Vertragsteil" byTime,
  (match p.operative.time,p.operativeTowardsOtherParty.time with
  | some approved,some effective => .check "Wirkung gegenüber dem anderen Teil folgt auf die erteilte Genehmigung" (approved ≤ effective)
  | _,_ => gap source "Genehmigung und inter partes maßgeblicher Wirksamkeitszeitpunkt sind unterschieden"),
  fact source "Die Genehmigung des Betreuungsgerichts gilt im konkreten rechtlichen Umfang des Ehevertrags"
    p.validForThisPreciselyIdentifiedMatter]

inductive CareRelation where
  | noneApplicable (checked : Evidence)
  | appointed (appointment : Appointment) (reservation : Reservation)
      (consent : Record Consent) (approval : Record CourtApproval)
  | unknown | disputed
  deriving Repr

inductive Participation where
  | personally
  | byCaretaker (actor : String)
  | byOtherRepresentative (actor : String) (legallyAuthorizedForThisContractDespiteAnyCare : Evidence)
  deriving Repr

structure SpouseParticipation where
  spouse : String
  formActor : String
  participation : Participation
  atConclusion : PersonFacts
  care : CareRelation
  deriving Repr

def SpouseParticipation.identity (p : SpouseParticipation) (c : Contract) (source : String) : Guard := .all [
  c.covers source,
  .check "Handelnde Person, vertretene Vertragsseite und Ehevertrag sind bezeichnet"
    (c.marriage.contains p.spouse && !p.formActor.isEmpty &&
      (p.formActor == match p.participation with
       | .personally => p.spouse
       | .byCaretaker actor | .byOtherRepresentative actor _ => actor))]

def SpouseParticipation.capable (p : SpouseParticipation) (c : Contract) : Guard :=
  match c.signed.time with
  | some closing =>
    if (p.atConclusion.limited closing).established then
      gap requiredConsentSource "Regeln für den konkreten Ehevertrag bei nur beschränkter Geschäftsfähigkeit sind gesondert zu beurteilen"
    else .all [p.atConclusion.adult closing,.deny (p.atConclusion.nullDeclaration closing)]
  | none => gap requiredConsentSource "Die Geschäftsfähigkeit bei Abgabe dieser Ehevertragserklärung ist festgestellt"

def SpouseParticipation.incapable (p : SpouseParticipation) (c : Contract) : Guard :=
  match c.signed.time with
  | some closing => p.atConclusion.incapable closing
  | none => gap incapableAgentSource "Die Geschäftsunfähigkeit in der Ehevertragsangelegenheit ist festgestellt"

def SpouseParticipation.reservationConsent (p : SpouseParticipation) (c : Contract) : Guard :=
  match p.participation,p.care with
  | .personally,.appointed appointment reservation _ _ =>
    if appointment.contract == c.id && appointment.spouse == p.spouse && !appointment.order.isEmpty then
      .all [p.identity c requiredConsentSource,reservation.required c appointment]
    else gap requiredConsentSource "Der Vorbehalt bezieht sich auf diese Person und dieselbe Bestellung"
  | .personally,.noneApplicable .yes => .bottom
  | .personally,.disputed | .personally,.noneApplicable .disputed =>
    fact requiredConsentSource "Die einschlägige Betreuung ist für diese Vertragserklärung streitig" .disputed
  | .personally,_ => gap requiredConsentSource "Betreuung und Anordnung eines Einwilligungsvorbehalts sind für diese Angelegenheit geprüft"
  | _,_ => .bottom

def SpouseParticipation.caretakerRole (p : SpouseParticipation) (c : Contract) (source : String) : Guard :=
  match p.participation,p.care with
  | .byCaretaker actor,.appointed appointment _ _ _ => .all [
    p.identity c source,appointment.covers c p.spouse source,
    .check "Der handelnde Vertreter ist der gesetzlich zugeordnete Betreuer" (actor == appointment.caretaker)]
  | .byCaretaker _,.disputed | .byCaretaker _,.noneApplicable .disputed =>
    fact source "Die Vertretungsmacht des handelnden Betreuers ist streitig" .disputed
  | .byCaretaker _,.noneApplicable .yes => .bottom
  | .byCaretaker _,_ => gap source "Die Bestellung des konkret handelnden Betreuers ist verifiziert"
  | _,_ => .bottom

def SpouseParticipation.consentAdequate (p : SpouseParticipation) (c : Contract) (t : Terms)
    (byTime : Tick) : Guard :=
  match p.care with
  | .appointed appointment _ consents approvals =>
    let special := t.identifiedChange consentApprovalSource
      "Die vollständige Prüfung enthält eine der gesetzlich genehmigungsbedürftigen güterrechtlichen Änderungen" Change.needsCourtConsent
    .all [appointment.covers c p.spouse requiredConsentSource,
      consents.guard "Zugeordnete Zustimmung des Betreuers" [requiredConsentSource] (fun consent => .all [
        consent.covers appointment c byTime,
        .any [.deny special,approvals.guard "Gerichtliche Genehmigung der bezeichneten Zustimmung" [consentApprovalSource]
          (fun approval => approval.covers appointment c (.guardianConsent consent.id) byTime consentApprovalSource)]])]
  | _ => gap requiredConsentSource "Eigenständige wirksame Zustimmung gerade des zuständigen Betreuers ist zugeordnet"

def SpouseParticipation.accepts (p : SpouseParticipation) (c : Contract) (t : Terms) (byTime : Tick) : Guard :=
  let own := Guard.all [p.identity c requiredConsentSource,p.capable c,
    .any [.deny (p.reservationConsent c),p.consentAdequate c t byTime]]
  let permittedCommunity := Guard.deny (t.identifiedChange communityBarSource
    "Die Vereinbarung führt Gütergemeinschaft ein oder hebt sie auf" Change.directCommunityChange)
  match p.participation,p.care with
  | .personally,_ => own
  | .byCaretaker _,.appointed appointment _ _ approvals => .all [
    p.caretakerRole c incapableAgentSource,p.incapable c,permittedCommunity,
    approvals.guard "Gerichtliche Genehmigung gerade des als Vertreter geschlossenen Vertrags" [contractApprovalSource]
      (fun approval => approval.covers appointment c .representedConclusion byTime contractApprovalSource)]
  | .byCaretaker _,_ => p.caretakerRole c incapableAgentSource
  | .byOtherRepresentative _ evidence,_ => .all [
    p.identity c requiredConsentSource,
    fact requiredConsentSource "Der handelnde sonstige Vertreter ist für genau diesen Ehevertrag auch bei einer Betreuung rechtlich befugt"
      evidence]

def SpouseParticipation.rules (p : SpouseParticipation) (c : Contract) (t : Terms) : List (Branch String) :=
  let subject := c.id ++ " / " ++ p.spouse ++ " / " ++ p.formActor
  let representative := p.caretakerRole c incapableAgentSource
  let incapacity := p.incapable c
  [emit "betreuter-mit-einwilligungsvorbehalt-braucht-zustimmung-zum-ehevertrag" subject
    "Der wirksame Einwilligungsvorbehalt in der konkreten Angelegenheit erfordert die Zustimmung des Betreuers."
    [requiredConsentSource] (p.reservationConsent c) c.signed.time,
   emit "zustimmung-des-betreuers-zur-gueterrechtsaenderung-braucht-genehmigung" subject
    "Bei der bezeichneten Güterstandsänderung braucht die Zustimmung des Betreuers eine gerichtliche Genehmigung."
    [consentApprovalSource] (.all [p.reservationConsent c,t.identifiedChange consentApprovalSource
      "Zugewinnausgleich wird eingeschränkt oder ausgeschlossen oder Gütergemeinschaft wird vereinbart oder aufgehoben" Change.needsCourtConsent])
    c.signed.time,
   emit "betreuer-kann-ehevertrag-fuer-geschaeftsfaehigen-nicht-abschliessen" subject
    "Für den konkret geschäftsfähigen Betreuten darf der Betreuer keinen Ehevertrag schließen."
    [capableBarSource] (.all [p.caretakerRole c capableBarSource,p.capable c]) c.signed.time,
   emit "betreuer-schliesst-fuer-geschaeftsunfaehigen-ehegatten" subject
    "Bei festgestellter Geschäftsunfähigkeit ist der Betreuer in der bezeichneten Angelegenheit der handelnde gesetzliche Vertreter."
    [incapableAgentSource] (.all [representative,incapacity]) c.signed.time,
   emit "betreuer-kann-fuer-geschaeftsunfaehigen-keine-guetergemeinschaft-aendern" subject
    "Für den geschäftsunfähigen Ehegatten darf der handelnde Betreuer Gütergemeinschaft weder vereinbaren noch aufheben."
    [communityBarSource] (.all [p.caretakerRole c communityBarSource,incapacity,
      t.identifiedChange communityBarSource "Die Vereinbarung führt Gütergemeinschaft ein oder hebt sie auf" Change.directCommunityChange])
    c.signed.time,
   emit "vertretungsweise-geschlossener-ehevertrag-braucht-betreuungsgericht" subject
    "Der Betreuer braucht zum Abschluss dieses Ehevertrags für den geschäftsunfähigen Ehegatten die Genehmigung des Betreuungsgerichts."
    [contractApprovalSource] (.all [p.caretakerRole c contractApprovalSource,incapacity]) c.signed.time]

end GermanLegalLean.BGB.MarriageContractCare
