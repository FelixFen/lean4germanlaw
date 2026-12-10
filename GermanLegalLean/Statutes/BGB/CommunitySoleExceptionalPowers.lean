import GermanLegalLean.Statutes.BGB.CommunitySoleManagement

namespace GermanLegalLean.BGB.CommunitySoleExceptionalPowers

open FamilySupport CommunityAssetHoldings CommunitySoleManagement MarriageContractEffects
open MarriageImpediments (Key)
open KinshipAndParentage (Event)
open MaritalPropertyAdministration (Prevention)

abbrev emergencyActSource := "bgb.1429.1.other-spouse-may-conduct-urgent-pool-transaction"
abbrev dualNamesSource := "bgb.1429.1.emergency-administration-in-own-or-managers-name"
abbrev emergencySuitSource := "bgb.1429.2.corresponding-emergency-conduct-of-litigation"
abbrev personalPermissionSource := "bgb.1430.1.court-may-replace-manager-consent-for-personal-affair"
abbrev businessDispensationSource := "bgb.1431.1.1.no-new-consent-for-independent-business-affairs"
abbrev unilateralAddressSource := "bgb.1431.1.2.address-business-unilateral-act-to-operating-spouse"
abbrev acquiescenceSource := "bgb.1431.2.1.knowledge-and-no-objection-equivalent-to-consent"
abbrev oppositionSource := "bgb.1431.3.1.objection-or-revocation-against-third-only-under-1412"

inductive EmergencySubject where
  | transaction (kind : String)
  | lawsuit (docket : String)
  deriving Repr

def EmergencySubject.id : EmergencySubject → String
  | .transaction kind | .lawsuit kind => kind

def EmergencySubject.source : EmergencySubject → String
  | .transaction _ => emergencyActSource
  | .lawsuit _ => emergencySuitSource

structure EmergencyReview where
  management : SoleManagement
  actor : String
  acting : String
  undertaking : EmergencySubject
  managerPrevented : Prevention
  actuallyUnableToTakeThisMeasureByThen : Evidence := .unknown
  preciselyConcernsThisPool : Evidence := .unknown
  dangerIfThisMeasureIsDelayed : Evidence := .unknown
  deriving Repr

def EmergencyReview.authorized (r : EmergencyReview) : Guard :=
  let source := r.undertaking.source
  .all [r.management.authority source,
    .check "Der beurteilte Vorgang und der andere Ehegatte sind für den beabsichtigten Einsatz eindeutig bestimmt"
      (r.actor == r.management.other && !r.acting.isEmpty && !r.undertaking.id.isEmpty),
    fact source "Es geht genau um ein Rechtsgeschäft oder einen Rechtsstreit dieses Gesamtguts" r.preciselyConcernsThisPool,
    fact source "Für den Verwalter liegt bei genau diesem Vorgang Krankheit oder Abwesenheit vor" r.managerPrevented.qualifies,
    fact source "Der Verwalter ist durch den bezeichneten Umstand rechtzeitig an gerade dieser Maßnahme gehindert"
      r.actuallyUnableToTakeThisMeasureByThen,
    fact source "Der Aufschub genau dieser Maßnahme ist gefährlich" r.dangerIfThisMeasureIsDelayed]

def EmergencyReview.rules (r : EmergencyReview) : List (Branch String) :=
  let subject := r.management.community.marriage.marriage ++ " / " ++ r.acting ++ " / " ++ r.undertaking.id
  let time := some r.management.community.reviewedAt
  let permitted := r.authorized
  [emit "andere-eheperson-darf-gesamtgut-bei-gefahr-notverwalten" subject
    "Der andere Ehegatte kann die konkret erforderliche Maßnahme der Notverwaltung treffen."
    [r.undertaking.source] permitted time,
   emit "notverwaltung-kann-im-eigenen-namen-erfolgen" subject
    "Der zur Notverwaltung berechtigte Ehegatte kann bei der konkreten Maßnahme im eigenen Namen handeln."
    [dualNamesSource] permitted time,
   emit "notverwaltung-kann-im-namen-des-verwalters-erfolgen" subject
    "Der zur Notverwaltung berechtigte Ehegatte kann bei der konkreten Maßnahme auch im Namen des verwaltenden Ehegatten handeln."
    [dualNamesSource] permitted time]

structure PersonalAffairReview where
  management : SoleManagement
  transaction : String
  purpose : String
  acting : String
  docket : String
  application : String
  petitioned : Event
  familyCourtCompetentForApplication : Evidence := .unknown
  managerRefusedConsentWithoutGoodReason : Evidence := .unknown
  transactionNeededForProperPersonalBusiness : Evidence := .unknown
  cannotAffectPoolWithoutThisConsent : Evidence := .unknown
  procedurallyProperApplicationForThisTransaction : Evidence := .unknown
  deriving Repr

def PersonalAffairReview.courtPower (a : PersonalAffairReview) : Guard :=
  let source := personalPermissionSource
  .all [a.management.authority source,
    .check "Antragsteller ist der andere Ehegatte. Rechtsgeschäft, Zweck, gerichtliche Akte und Antrag sind bezeichnet."
      (a.acting == a.management.other && !a.transaction.isEmpty && !a.purpose.isEmpty &&
        !a.docket.isEmpty && !a.application.isEmpty),
    a.petitioned.byCutoff source "Der zugeordnete Antrag ist beim Familiengericht bis zum Bewertungszeitpunkt gestellt"
      a.management.community.reviewedAt,
    fact source "Für diesen Antrag ist das bezeichnete Gericht als Familiengericht zuständig"
      a.familyCourtCompetentForApplication,
    fact source "Antrag ist rechtlich dem konkreten Geschäft dieses Ehegatten zugeordnet"
      a.procedurallyProperApplicationForThisTransaction,
    fact source "Der Ehegatte muss dieses Geschäft zur ordnungsmäßigen Besorgung seiner persönlichen Angelegenheiten vornehmen"
      a.transactionNeededForProperPersonalBusiness,
    fact source "Das Geschäft wirkt ohne Zustimmung des Verwalters rechtlich nicht für das bezeichnete Gesamtgut"
      a.cannotAffectPoolWithoutThisConsent,
    fact source "Der verwaltende Ehegatte verweigert die konkrete Zustimmung ohne ausreichenden Grund"
      a.managerRefusedConsentWithoutGoodReason]

def PersonalAffairReview.rule (a : PersonalAffairReview) : Branch String :=
  emit "familiengericht-kann-verwalterzustimmung-fuer-persoenliche-angelegenheit-ersetzen"
    (a.transaction ++ " / " ++ a.docket ++ " / " ++ a.application)
    "Das Familiengericht kann auf diesen Antrag die für die persönliche Angelegenheit erforderliche Zustimmung des Verwalters ersetzen."
    [personalPermissionSource] a.courtPower a.petitioned.time

structure Enterprise where
  management : SoleManagement
  id : String
  operator : String
  venture : String
  commenced : Event
  isOperatedIndependentlyByOtherSpouse : Evidence := .unknown
  deriving Repr

def Enterprise.bound (e : Enterprise) (source : String) : Guard := .all [
  e.management.authority source,
  .check "Betrieb und betreibender anderer Ehegatte sind zugeordnet"
    (e.operator == e.management.other && !e.id.isEmpty && !e.venture.isEmpty),
  e.commenced.byCutoff source "Erwerbsgeschäft ist bis zum beurteilten Zeitpunkt aufgenommen" e.management.community.reviewedAt,
  fact source "Der Ehegatte betreibt gerade dieses Erwerbsgeschäft selbständig"
    e.isOperatedIndependentlyByOtherSpouse]

structure ManagerConsent where
  manager : String
  business : String
  consent : String
  delivered : Event
  authorizesIndependentOperation : Evidence := .unknown
  deriving Repr

def ManagerConsent.matches (c : ManagerConsent) (e : Enterprise) : Bool :=
  c.manager == e.management.manager && c.business == e.id && !c.consent.isEmpty

def ManagerConsent.covers (c : ManagerConsent) (e : Enterprise) : Guard := .all [
  .check "Die Einwilligung betrifft genau das vom anderen Ehegatten selbständig betriebene Erwerbsgeschäft" (c.matches e),
  c.delivered.byCutoff businessDispensationSource "Diese Einwilligung liegt im maßgeblichen Zeitraum vor"
    e.management.community.reviewedAt,
  fact businessDispensationSource "Die Einwilligung des Verwalters zur selbständigen Geschäftstätigkeit ist wirksam"
    c.authorizesIndependentOperation]

structure ManagerAwareness where
  manager : String
  business : String
  occurred : Event
  knowsTheOtherOperatesThisIndependentBusiness : Evidence := .unknown
  deriving Repr

def ManagerAwareness.knows (k : ManagerAwareness) (e : Enterprise) : Guard :=
  let source := acquiescenceSource
  if k.manager != e.management.manager || k.business != e.id then
    gap source "Kenntnisbeleg ist gerade diesem Verwalter und diesem Erwerbsgeschäft zugeordnet"
  else .all [
    k.occurred.byCutoff source "Kenntniserlangung von der selbständigen Geschäftstätigkeit ist zeitlich festgestellt"
      e.management.community.reviewedAt,
    (match k.occurred.time,e.commenced.time with
    | some known,some started => .check "Der Verwalter erlangt Kenntnis vom bereits aufgenommenen Geschäftsbetrieb" (started ≤ known)
    | _,_ => gap source "Geschäftsaufnahme und Kenntniserlangung sind demselben Betrieb zeitlich zugeordnet"),
    fact source "Der Verwalter weiß von gerade dieser selbständigen Geschäftstätigkeit"
      k.knowsTheOtherOperatesThisIndependentBusiness]

inductive OppositionKind where
  | objection | revocation
  deriving BEq, Repr

structure RestrictiveAct where
  business : String
  issuedBy : String
  id : String
  kind : OppositionKind
  operative : Event
  limitsThePermissionForThisIndependentBusiness : Evidence := .unknown
  deriving Repr

def RestrictiveAct.internal (r : RestrictiveAct) (e : Enterprise) : Guard := .all [
  .check "Einspruch oder Widerruf betrifft gerade dieses Erwerbsgeschäft und stammt vom verwaltenden Ehegatten"
    (r.business == e.id && r.issuedBy == e.management.manager && !r.id.isEmpty),
  r.operative.byCutoff oppositionSource "Die Einschränkung ist intern bis zum geprüften Zeitpunkt wirksam erklärt"
    e.management.community.reviewedAt,
  fact oppositionSource "Dieser Einspruch oder Widerruf beschränkt die selbständige Geschäftstätigkeit im gesetzlich maßgeblichen Umfang"
    r.limitsThePermissionForThisIndependentBusiness]

inductive BusinessMatter where
  | transaction
  | litigation
  | unilateral (addressedTo : String)
  deriving Repr

structure BusinessAction where
  enterprise : String
  operator : String
  third : String
  id : String
  matter : BusinessMatter
  arisesOutOfThisBusinessOperation : Evidence := .unknown
  deriving Repr

def BusinessAction.relevant (b : BusinessAction) (e : Enterprise) (source : String) : Guard := .all [
  e.bound source,
  .check "Rechtsgeschäft oder Streit betrifft den bezeichneten Betrieb, Betreiber und Dritten"
    (b.enterprise == e.id && b.operator == e.operator && !b.id.isEmpty && !b.third.isEmpty &&
      !e.management.community.marriage.contains b.third),
  fact source "Das konkrete Geschäft oder der Rechtsstreit ergibt sich rechtlich aus dem Betrieb dieses Erwerbsgeschäfts"
    b.arisesOutOfThisBusinessOperation]

def BusinessMatter.matchesSituation (b : BusinessMatter) (s : ProtectedSituation) : Bool :=
  match b,s with
  | .litigation,.judgment .. | .transaction,.transaction .. | .unilateral _,.transaction .. => true
  | _,_ => false

inductive KnowledgeProof where
  | checked (atTime : Tick) (known grosslyUnaware : Evidence)
  | unknown | disputed
  deriving Repr

inductive LegacyProof where
  | entry (entry : LegacyRegistration) (defense : ThirdPartyDefense)
  | excluded (reviewed : Evidence)
  | unknown | disputed
  deriving Repr

structure ExternalOpposition where
  restriction : String
  actor : String
  action : String
  externalSubject : ProtectedSituation
  knowledge : KnowledgeProof := .unknown
  legacy : LegacyProof := .unknown
  correspondenceTo1412Confirmed : Evidence := .unknown
  deriving Repr

def ExternalOpposition.matches (o : ExternalOpposition) (r : RestrictiveAct) (b : BusinessAction) : Bool :=
  o.restriction == r.id && o.actor == b.third && o.action == b.id && o.externalSubject.id == b.id

def ExternalOpposition.publicityFor (o : ExternalOpposition) (agreement : OperativeAgreement)
    (b : BusinessAction) (source : String) : Guard :=
  let knowledge := match o.knowledge with
    | .checked checked known gross =>
      if o.externalSubject.start.time != some checked then gap source "Der Kenntnisbefund betrifft den gesetzlichen Zeitpunkt nach § 1412"
      else if known == .yes && gross == .yes then
        fact source "Kenntnis und gleichzeitig grob fahrlässige Unkenntnis sind widersprüchlich belegt" .disputed
      else .any [
        fact source "Der Dritte kannte den maßgeblichen Umstand rechtzeitig" known,
        fact source "Der Dritte blieb bei diesem Vorgang aufgrund grober Fahrlässigkeit in Unkenntnis" gross]
    | .unknown => gap source "Die Kenntnis des bezeichneten Dritten wurde zum maßgeblichen Zeitpunkt geprüft"
    | .disputed => fact source "Kenntnis oder grob fahrlässige Unkenntnis sind streitig" .disputed
  let entry := match o.legacy with
    | .entry entry defense =>
      if defense.target.id == o.externalSubject.id && defense.target.start.time == o.externalSubject.start.time &&
          defense.target.source == o.externalSubject.source && defense.third == b.third && defense.spouse == b.operator then
        entry.supports defense agreement
      else gap source "Eintragsbeleg und Einwendung betreffen denselben Rechtsstreit oder dasselbe Rechtsgeschäft sowie diesen Dritten"
    | .excluded .yes => Guard.bottom
    | .excluded .disputed | .disputed => fact source "Anwendbarkeit einer fortwirkenden Eintragung ist streitig" .disputed
    | _ => gap source "Eine gegebenenfalls fortwirkende Eintragung ist für diesen Vorgang geprüft"
  .any [knowledge,entry]

def ExternalOpposition.publicity (o : ExternalOpposition) (e : Enterprise) (b : BusinessAction) : Guard :=
  o.publicityFor e.management.community.agreement b oppositionSource

def ExternalOpposition.againstThirdFor (o : ExternalOpposition) (r : RestrictiveAct)
    (agreement : OperativeAgreement) (atTime asOf : Tick) (b : BusinessAction) (source : String)
    (relevantAction internalEffect : Guard) : Guard :=
  .all [relevantAction,internalEffect,
    if !o.matches r b then
      gap source "Kenntnis oder Registerfortwirkung betreffen denselben Einspruch, Vorgang und Dritten"
    else if !b.matter.matchesSituation o.externalSubject then
      gap source "Die Prüfung nach § 1412 verwendet die passende Verfahrensart für dieses Geschäft oder rechtskräftige Urteil"
    else if o.externalSubject.start.time != some atTime then
      gap source "Der Beleg gehört zur Vornahme des Geschäfts oder zur Rechtshängigkeit des konkret geprüften Rechtsstreits"
    else .all [
      o.externalSubject.bound asOf,
      (match r.operative.time with
      | some started => .check "Die Beschränkung galt bereits am gesetzlich maßgeblichen Zeitpunkt" (started ≤ atTime)
      | none => gap source "Die Wirksamkeitszeit der Beschränkung ist zugeordnet"),
      fact source "Für dieses Geschäft oder Urteil ist der Kenntnis- oder Bekanntmachungsgegenstand bei Anwendung von § 1412 rechtlich zugeordnet"
        o.correspondenceTo1412Confirmed,
      o.publicityFor {agreement with contract.asOf := asOf} b source]]

def ExternalOpposition.againstThird (o : ExternalOpposition) (r : RestrictiveAct)
    (e : Enterprise) (b : BusinessAction) : Guard :=
  o.againstThirdFor r e.management.community.agreement e.management.community.reviewedAt
    e.management.community.agreement.contract.asOf b oppositionSource
    (b.relevant e oppositionSource) (r.internal e)

structure BusinessReview where
  enterprise : Enterprise
  liveOrder : Option ManagerConsent := none
  approvalFileComplete : Evidence := .unknown
  awareness : Option ManagerAwareness := none
  restrictions : List RestrictiveAct := []
  publicity : List ExternalOpposition := []
  oppositionHistoryComplete : Evidence := .unknown
  deriving Repr

private def absenceOutsideClosedFile (source label : String) (complete : Evidence) : Guard :=
  match complete with
  | .yes => .bottom
  | .disputed => fact source label .disputed
  | _ => gap source label

def BusinessReview.direct (r : BusinessReview) : Guard :=
  let missing := absenceOutsideClosedFile businessDispensationSource
    "Die konkrete Einwilligung des Verwalters ist für diesen Betrieb geprüft" r.approvalFileComplete
  match r.liveOrder with
  | some permission => .any [permission.covers r.enterprise,missing]
  | none => missing

def BusinessReview.knows (r : BusinessReview) : Guard :=
  match r.awareness with
  | some notice => notice.knows r.enterprise
  | none => gap acquiescenceSource "Kenntnis des Verwalters vom selbständigen Erwerbsgeschäft ist geprüft"

def BusinessReview.objection (r : BusinessReview) (scope : RestrictiveAct → Guard)
    (kind : Option OppositionKind := none) : Guard := .any (
  (r.restrictions.filter (fun o => kind.all (· == o.kind))).map scope ++
    [absenceOutsideClosedFile oppositionSource "Vollständigkeit der Einspruchs- und Widerrufsakte ist geprüft" r.oppositionHistoryComplete])

def BusinessReview.tacit (r : BusinessReview) : Guard := .all [
  r.enterprise.bound acquiescenceSource,r.knows,
  .deny (r.objection (fun o => o.internal r.enterprise) (some .objection))]

def BusinessReview.publicEffect (r : BusinessReview) (b : BusinessAction) : Guard :=
  r.objection (fun restriction => .all [restriction.internal r.enterprise,
    match r.publicity.filter (fun proof => proof.matches restriction b) with
    | [review] => review.againstThird restriction r.enterprise b
    | [] => gap oppositionSource "Für diesen Einspruch oder Widerruf ist die Wirkung gegenüber gerade diesem Dritten zu diesem Vorgang geprüft"
    | _ => fact oppositionSource "Der bezeichneten Beschränkung sind mehrere widersprechend zu prüfende Drittbelege zugeordnet" .disputed])

def BusinessReview.dispenses (r : BusinessReview) (b : BusinessAction) : Guard := .all [
  b.relevant r.enterprise businessDispensationSource,.any [r.direct,r.knows],
  .deny (r.publicEffect b)]

def BusinessReview.rules (r : BusinessReview) (b : BusinessAction) : List (Branch String) :=
  let subject := r.enterprise.venture ++ " / " ++ b.id ++ " / " ++ b.third
  let time := some r.enterprise.management.community.reviewedAt
  let permitted := r.dispenses b
  let basic := [emit "selbstaendiges-erwerbsgeschaeft-keine-zusaetzliche-verwalterzustimmung" subject
      "Für dieses aus dem selbständigen Erwerbsgeschäft folgende Geschäft ist eine gesonderte Zustimmung des Verwalters entbehrlich."
      [businessDispensationSource] permitted time,
    emit "kenntnis-ohne-einspruch-des-verwalters-gilt-als-einwilligung" subject
      "Die Kenntnis vom selbständigen Erwerbsgeschäft ohne Einspruch steht einer Einwilligung gleich."
      [acquiescenceSource] r.tacit time,
    emit "beschraenkung-des-erwerbsgeschaefts-drittem-entgegenhaltbar" subject
      "Der konkrete Einspruch oder Widerruf wirkt gegenüber diesem Dritten nach den Maßgaben des § 1412."
      [oppositionSource] (r.publicEffect b) time]
  match b.matter with
  | .unilateral addressedTo =>
    basic ++ [emit "einseitiges-geschaeft-an-betreibenden-ehegatten-gerichtet" subject
      "Das einseitige Geschäft ist dem für dieses Erwerbsgeschäft zuständigen Ehegatten gegenüber vorgenommen."
      [unilateralAddressSource] (.all [permitted,
        .check "Adressat ist der selbständig betreibende Ehegatte" (addressedTo == r.enterprise.operator)]) time]
  | _ => basic

end GermanLegalLean.BGB.CommunitySoleExceptionalPowers
