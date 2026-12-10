import GermanLegalLean.Statutes.BGB.PartnershipMemberContributions

namespace GermanLegalLean.BGB.PartnershipSharesAndRights

open PartnershipFormationAndSeat PartnershipMemberContributions
open PaidBusinessManagement (fact gap chronology ordered)
open PerformanceBreach (Occurrence)
open Obligations (Datum)
open Std.Internal (Rat)

abbrev consentSource := "bgb.711.1.1.transfer-of-partnership-share-needs-other-partners-consent"
abbrev ownShareSource := "bgb.711.1.2.society-cannot-acquire-own-shares"
abbrev successionSource := "bgb.711.2.1.share-passes-to-heir-under-valid-continuation-clause"
abbrev heirQuotasSource := "bgb.711.2.2.each-of-multiple-heirs-receives-share-according-to-inheritance-quota"
abbrev noJointEstateSource := "bgb.711.2.3.joint-estate-rules-excluded-for-these-shares"
abbrev unassignableSource := "bgb.711a.0.1.partnership-rights-generally-not-transferable"
abbrev managementExceptionSource := "bgb.711a.0.2.management-claims-payable-outside-liquidation-exempted"
abbrev profitExceptionSource := "bgb.711a.0.2.claim-to-profit-share-exempted"
abbrev liquidationExceptionSource := "bgb.711a.0.2.claim-to-liquidation-proceeds-exempted"

inductive Buyer where
  | sameCompany (ref : Ref)
  | otherPerson (identity : String) (distinctFromSocietyAsLegalPerson : Evidence)
  | unknown | disputed
  deriving Repr

def Buyer.isCompany (w : Buyer) (c : Company) : Guard :=
  match w with
  | .sameCompany ref =>
    if ref == c.formation.ref then fact ownShareSource "Erwerber ist die Gesellschaft selbst, deren Anteil übertragen werden soll" .yes
    else gap ownShareSource "Identität des tatsächlichen Erwerbers gerade mit der betroffenen Gesellschaft ist nicht belegt"
  | .otherPerson who distinct =>
    if who.isEmpty then gap ownShareSource "Andere Erwerberperson ist konkret zu bezeichnen"
    else if who == c.formation.ref.company && distinct == .yes then
      fact ownShareSource "Als anderer Rechtsträger bezeichneter Erwerber trägt dieselbe Identität wie die Gesellschaft" .disputed
    else if distinct == .yes then .deny (fact ownShareSource "Die bezeichnete andere Person unterscheidet sich rechtlich von der Gesellschaft" distinct)
    else if distinct == .disputed then fact ownShareSource "Identität der Gesellschaft und des Erwerbers ist streitig" .disputed
    else gap ownShareSource "Rechtlich festgestellte Abgrenzung von Erwerber und Gesellschaft"
  | .unknown => gap ownShareSource "Person des Erwerbers dieses Gesellschaftsanteils"
  | .disputed => fact ownShareSource "Person des Erwerbers ist streitig" .disputed

structure Transfer where
  ref : Ref
  id : String
  interest : String
  owner : String
  buyer : Buyer
  proposed : Occurrence
  priorContext : Members
  memberSetImmediatelyBeforeDisposition : Evidence := .unknown
  ownerHoldsSpecificShare : Evidence := .unknown
  necessaryOtherConditionsOfThisActualDisposition : Evidence := .unknown
  deriving Repr

private def Transfer.describes (t : Transfer) (c : Company) (source : String) : Guard := .all [
  c.memberRulesApply t.proposed.atTime,
  .check "Vorgang betrifft genau diesen Anteil eines Mitglieds der rechtlich bestimmten Gesellschaft"
    (t.ref == c.formation.ref && !t.owner.isEmpty && !t.id.isEmpty && !t.interest.isEmpty && !t.proposed.name.isEmpty),
  t.proposed.observed c.formation.asOf "Konkreter Verfügungsvorgang über den Gesellschaftsanteil ist festgestellt" [source],
  chronology source [c.formation.founded,t.proposed],
  fact source "Dem Übertragenden steht gerade der bezeichnete konkrete Gesellschaftsanteil zu" t.ownerHoldsSpecificShare]

def Transfer.assigned (t : Transfer) (c : Company) (source : String) : Guard := .all [t.describes c source,
  t.priorContext.matches c.formation t.proposed.atTime source,
  .check "Der tatsächliche Anteilseigner ist als Gesellschafter im vollständigen Mitgliederbestand erfasst"
    (t.priorContext.people.contains t.owner),
  fact source "Der Mitgliederbestand ist für den Zeitpunkt unmittelbar vor der Anteilsverfügung festgestellt" t.memberSetImmediatelyBeforeDisposition]

def Transfer.ownShareAcquisitionExcluded (t : Transfer) (c : Company) : Guard := .all [t.describes c ownShareSource,t.buyer.isCompany c]

inductive ConsentMode where | beforeDisposition | afterDisposition
  deriving Repr

structure PartnerConsent where
  ref : Ref
  transfer : String
  interest : String
  partner : String
  consentEffective : Occurrence
  mode : ConsentMode
  effectiveConsentForThisDisposition : Evidence := .unknown
  requiredOrderAtSharedMarker : Evidence := .unknown
  retroactiveAsToThisTransfer : Evidence := .unknown
  deriving Repr

def PartnerConsent.applies (p : PartnerConsent) (t : Transfer) (c : Company) (who : String) : Guard :=
  if p.ref != t.ref || p.transfer != t.id || p.interest != t.interest || p.partner != who then
    gap consentSource "Erklärung muss zum konkreten zustimmungspflichtigen Geschäft und zuständigen anderen Gesellschafter gehören"
  else .all [
    .check "Tatsächlich wirksame Zustimmung ist mit einem eindeutigen Ereignis belegt" !p.consentEffective.name.isEmpty,
    p.consentEffective.observed c.formation.asOf "Zustimmung gerade dieses anderen Gesellschafters wurde rechtlich wirksam" [consentSource],
    chronology consentSource [c.formation.founded,t.proposed,p.consentEffective],
    (match p.mode with
    | .beforeDisposition => followsOrSameEvent consentSource "Einwilligung oder vorweggenommene Zustimmung erfasst den Zeitpunkt der Verfügung"
      p.consentEffective t.proposed p.requiredOrderAtSharedMarker
    | .afterDisposition => .all [
      ordered consentSource "Rechtlich wirksame Genehmigung ist erst nach der wirklichen Verfügung erteilt" t.proposed p.consentEffective p.requiredOrderAtSharedMarker,
      fact consentSource "Die konkret zugegangene Genehmigung wirkt im geprüften Verhältnis auf diese Anteilsverfügung zurück"
        p.retroactiveAsToThisTransfer]),
    fact consentSource "Die Erklärung wirkt für diesen Gesellschafter als Zustimmung zu der konkret bezeichneten Anteilsverfügung"
      p.effectiveConsentForThisDisposition]

inductive ConsentRecord where
  | consent (details : PartnerConsent)
  | affirmativelyNoEffectiveConsent (checkedForThisTransfer : Evidence)
  | unknown | disputed
  deriving Repr

structure ConsentEntry where
  member : String
  evidence : ConsentRecord
  deriving Repr

structure ConsentFile where
  ref : Ref
  transfer : String
  entries : List ConsentEntry
  deriving Repr

private def ConsentRecord.singleAssessment (r : ConsentRecord) (t : Transfer) (c : Company) (who : String) : Guard :=
  match r with
  | .consent data => data.applies t c who
  | .affirmativelyNoEffectiveConsent checked =>
    if checked == .yes then .deny (fact consentSource "Für diese Anteilsverfügung fehlt nach Prüfung die wirksame Zustimmung dieses anderen Gesellschafters" checked)
    else if checked == .disputed then fact consentSource "Rechtlich wirksame Zustimmung dieses anderen Gesellschafters ist streitig" checked
    else gap consentSource "Fehlen oder Vorliegen der rechtlich wirksamen Zustimmung zu dieser Verfügung"
  | .unknown => gap consentSource "Zustimmung des konkret anderen Gesellschafters noch ungeklärt"
  | .disputed => fact consentSource "Zustimmung des konkret anderen Gesellschafters ist streitig" .disputed

def ConsentFile.forPartner (f : ConsentFile) (t : Transfer) (c : Company) (who : String) : Guard :=
  let records := f.entries.filter (·.member == who)
  match records with
  | [] => gap consentSource "Wirksame Zustimmung des konkret anderen Gesellschafters muss noch geklärt werden"
  | [row] => row.evidence.singleAssessment t c who
  | several =>
    let answers := several.map (fun row => row.evidence.singleAssessment t c who)
    let approval := Guard.any answers
    let explicitAbsence := several.any fun row => match row.evidence with
      | .affirmativelyNoEffectiveConsent .yes => true
      | _ => false
    if (approval.established && explicitAbsence) || (approval.premises.any (fun p => p.evidence == .disputed)) then
      fact consentSource "Festgestellte Zustimmung und gegenteiliger positiver Prüfbeleg für diesen Gesellschafter widersprechen sich" .disputed
    else if approval.established then approval
    else if explicitAbsence then .deny (fact consentSource "Nach vollständiger Prüfung besteht keine wirksame Zustimmung dieser Person" .yes)
    else gap consentSource "Die vorgelegten einzelnen Erklärungen entscheiden das Vorliegen einer wirksamen Zustimmung noch nicht"

def ConsentFile.allOthers (f : ConsentFile) (t : Transfer) (c : Company) : Guard :=
  if f.ref != t.ref || f.transfer != t.id then gap consentSource "Zustimmungsakte gehört zur konkret geprüften anderen Übertragung"
  else
    let others := t.priorContext.people.filter (· != t.owner)
    let acts := f.entries.filterMap (fun row => match row.evidence with
      | .consent data => if row.member == data.partner && others.contains row.member && data.ref == t.ref &&
          data.transfer == t.id && data.interest == t.interest && data.effectiveConsentForThisDisposition == .yes then some data.consentEffective else none
      | _ => none)
    let coherent := chronology consentSource (c.formation.founded :: t.proposed :: acts)
    if !coherent.established then coherent
    else .all [t.assigned c consentSource,.all (others.map (f.forPartner t c))]

inductive DispositionPermission where
  | statutory (review : DefaultReview) (file : ConsentFile)
  | otherwiseAgreed (deviation : Deviation) (specificallyAllowedByThisRule : Evidence)
  | unknown | disputed
  deriving Repr

def Transfer.allowedBySection711 (t : Transfer) (c : Company) (r : DispositionPermission) : Guard := .all [
  t.describes c consentSource,.deny (t.buyer.isCompany c),
  match r with
  | .statutory review file => .all [review.statutory c (.chapter .section711) t.proposed.atTime,file.allOthers t c]
  | .otherwiseAgreed a allowed => .all [
    a.permitted c (.chapter .section711) t.proposed.atTime,
    chronology consentSource [c.formation.founded,a.adopted,t.proposed],
    fact consentSource "Die konkrete gesellschaftsvertragliche Regelung lässt genau diese Anteilsübertragung wirksam zu" allowed]
  | .unknown => gap consentSource "Zustimmung der anderen Gesellschafter oder wirksame abweichende Gestaltung"
  | .disputed => fact consentSource "Zulässigkeit der Übertragung im Hinblick auf die anderen Gesellschafter ist streitig" .disputed]

def Transfer.controllingDisposition (t : Transfer) (c : Company) (r : DispositionPermission) : Guard := .all [
  t.allowedBySection711 c r,
  fact consentSource "Die sonstigen rechtlichen Voraussetzungen der konkreten tatsächlich erklärten Anteilsverfügung sind selbständig geklärt"
    t.necessaryOtherConditionsOfThisActualDisposition]

structure SuccessionClause where
  ref : Ref
  agreed : Occurrence
  legallyIncludesThisDecedentAndHeirs : Evidence := .unknown
  stillAppliesAtDeath : Evidence := .unknown
  afterFormationAtSharedMarker : Evidence := .unknown
  effectiveAtDeathSharedMarker : Evidence := .unknown
  previouslyAgreedAndAdoptedInThisContract : Evidence := .unknown
  deriving Repr

structure Heir where
  beneficiary : String
  heirOfThisDecedentAtDeath : Evidence := .unknown
  statutoryOrTestamentaryQuota : Datum Rat := .unknown
  deriving Repr

structure DeathShare where
  ref : Ref
  deceased : String
  interest : String
  death : Occurrence
  activeBeforeDeath : Members
  beforeTheActualDeathInThisMembershipSet : Evidence := .unknown
  ownedShareImmediatelyBeforeDeath : Evidence := .unknown
  shareHeldAtDeath : Datum Rat := .unknown
  clause : SuccessionClause
  heirs : List Heir
  completeEligibleHeirsForClause : Evidence := .unknown
  deriving Repr

def DeathShare.triggered (d : DeathShare) (c : Company) : Guard := .all [
  d.activeBeforeDeath.matches c.formation d.death.atTime successionSource,
  .check "Tod, Gesellschaft, ursprünglicher Inhaber und genau dessen Gesellschaftsanteil sind zugeordnet"
    (d.ref == c.formation.ref && d.clause.ref == d.ref && d.activeBeforeDeath.people.contains d.deceased &&
      !d.death.name.isEmpty && !d.interest.isEmpty && !d.clause.agreed.name.isEmpty),
  d.death.observed c.formation.asOf "Tod des konkret beteiligten Gesellschafters ist tatsächlich festgestellt" [successionSource],
  d.clause.agreed.observed c.formation.asOf "Gesellschaftsvertragliche Nachfolgeklausel ist tatsächlich getroffen" [successionSource],
  chronology successionSource [c.formation.founded,d.clause.agreed,d.death],
  (if d.clause.agreed.atTime < c.formation.founded.atTime then
    fact successionSource "Vorherige Nachfolgevereinbarung wurde in genau diesen Gesellschaftsvertrag wirksam übernommen"
      d.clause.previouslyAgreedAndAdoptedInThisContract
  else followsOrSameEvent successionSource "Nachfolgeklausel ist Teil des wirksam abgeschlossenen Gesellschaftsvertrags"
    c.formation.founded d.clause.agreed d.clause.afterFormationAtSharedMarker),
  ordered successionSource "Nachfolgeklausel galt bereits vor dem maßgeblichen Tod"
    d.clause.agreed d.death d.clause.effectiveAtDeathSharedMarker,
  fact successionSource "Mitgliederbestand erfasst gerade die Rechtslage unmittelbar vor dem tatsächlichen Tod" d.beforeTheActualDeathInThisMembershipSet,
  fact successionSource "Der bezeichnete Anteil stand dem verstorbenen Gesellschafter unmittelbar zuvor tatsächlich zu" d.ownedShareImmediatelyBeforeDeath,
  fact successionSource "Die geprüfte Vertragsklausel erfasst diesen Verstorbenen, den wirklichen Erbfall und die konkret erfasste Nachfolge"
    d.clause.legallyIncludesThisDecedentAndHeirs,
  fact successionSource "Gesellschaftsvertragliche Nachfolgeklausel galt im konkreten Todesfall" d.clause.stillAppliesAtDeath]

def DeathShare.successor (d : DeathShare) (c : Company) (who : String) : Guard := .all [d.triggered c,
  match d.heirs.filter (·.beneficiary == who) with
  | [] => if d.completeEligibleHeirsForClause == .yes then .bottom else gap successionSource "Erbenstellung dieser Person in genau diesem Erbfall"
  | [heir] => .all [.check "Person des Begünstigten ist bezeichnet und vom Verstorbenen unterschieden" (!who.isEmpty && who != d.deceased),
      fact successionSource "Diese Person ist nach der konkreten Klausel berücksichtigter Erbe in genau diesem Erbfall" heir.heirOfThisDecedentAtDeath]
  | _ => fact successionSource "Mehrfach erfasste Erbenstellung für denselben konkreten Nachfolger" .disputed]

def DeathShare.multipleSuccessorsFor (d : DeathShare) (c : Company) (who : String) : Guard := .all [d.successor c who,
  fact heirQuotasSource "Vollständiger Kreis der Erben und ihre Einbeziehung in genau diese Nachfolgeklausel sind festgestellt" d.completeEligibleHeirsForClause,
  .check "Mehrere verschiedene Erben teilen den bezeichneten Gesellschaftsanteil"
    (2 ≤ d.heirs.length && distinctPeople (d.heirs.map (·.beneficiary))),
  .all (d.heirs.map (fun heir => fact heirQuotasSource "Bezeichneter Erbe ist am konkreten Erbfall beteiligt" heir.heirOfThisDecedentAtDeath))]

def DeathShare.withAllocatedHeirQuota (d : DeathShare) (c : Company) (who : String) (next : Rat → Guard) : Guard :=
  let hypotheses := Guard.all [d.multipleSuccessorsFor c who,
    .all (d.heirs.map (fun heir =>
      heir.statutoryOrTestamentaryQuota.checked "Geprüfte, rechtlich feststehende Erbquote dieses Erben" [heirQuotasSource] fun q =>
        .check "Die Erbquote liegt über null und höchstens bei eins" (0 < q && q ≤ 1)))]
  if !hypotheses.established then hypotheses
  else .all [hypotheses,d.shareHeldAtDeath.checked "Anteil des Erblassers an dieser Gesellschaft unmittelbar vor dem Tod" [heirQuotasSource] fun held =>
    let quotas := d.heirs.filterMap (fun heir => match heir.statutoryOrTestamentaryQuota with
      | .found q => some (heir.beneficiary,q)
      | _ => none)
    .all [.check "Die Erbquoten erfassen nachweislich die ganze Erbzuordnung, die eingehende Beteiligung höchstens den vollen Anteil"
            (0 < held && held ≤ 1 && quotas.foldl (fun sum row => sum + row.2) (0 : Rat) == 1),
      match quotas.find? (fun pair => pair.1 == who) with
      | none => .bottom
      | some (_,q) => next (held * q)]]

def DeathShare.noJointEstateForInterest (d : DeathShare) (c : Company) (who : String) : Guard := .all [
  d.multipleSuccessorsFor c who,
  fact noJointEstateSource "Der gesetzlich entsprechend der Erbquote auf diesen Erben übergehende Anteil fällt insoweit nicht unter die Erbengemeinschaftsregeln" .yes]

inductive RightKind where
  | membershipRight (specification : String)
  | managementClaim (forExactlyThisCompany : Evidence) (canSeekSatisfactionOutsideLiquidation : Evidence)
  | profitClaim (rightToTheConcreteProfitShare : Evidence)
  | liquidationClaim (rightToTheConcreteLiquidationPosition : Evidence)
  deriving Repr

structure FormerMembership where
  ref : Ref
  rightId : String
  retiredPartner : String
  departure : Occurrence
  rightStayedWithThatPersonFromTheFormerMembership : Evidence := .unknown
  timingAtSharedMarker : Evidence := .unknown
  deriving Repr

structure SeparateRight where
  ref : Ref
  holder : String
  rightId : String
  reviewAt : Tick
  duringMembership : Members
  rightArisesFromThisCompanyRelationship : Evidence := .unknown
  identifiedKind : Datum RightKind
  former : Datum (Option FormerMembership) := .found none
  deriving Repr

def SeparateRight.memberConnection (r : SeparateRight) (c : Company) : Guard :=
  r.former.checked "Bindung des Rechts an eine aktuelle oder nachweislich beendete Mitgliedschaft" [unassignableSource] fun
    | none => r.duringMembership.matches c.formation r.reviewAt unassignableSource
    | some prior => .all [
      r.duringMembership.matches c.formation r.duringMembership.atTime unassignableSource,
      .check "Tatsächlich ausgeschiedenes Mitglied und konkret fortbestehendes Recht sind genau dieser Gesellschaft zugeordnet"
        (prior.ref == r.ref && prior.retiredPartner == r.holder && prior.rightId == r.rightId && !prior.departure.name.isEmpty &&
          r.duringMembership.atTime < prior.departure.atTime),
      prior.departure.observed r.reviewAt "Konkretes vorausgegangenes Ausscheiden des bisherigen Mitglieds ist rechtlich festgestellt" [unassignableSource],
      chronology unassignableSource [c.formation.founded,prior.departure],
      (if prior.departure.atTime == r.reviewAt then fact unassignableSource "Ausscheiden geht der Prüfung des früheren Mitgliedschaftsrechts bei gleicher Marke voraus"
        prior.timingAtSharedMarker else .top),
      fact unassignableSource "Das heute geprüfte Recht steht dieser Person aus ihrer früheren Mitgliedschaft rechtlich weiterhin zu"
        prior.rightStayedWithThatPersonFromTheFormerMembership]

def SeparateRight.bound (r : SeparateRight) (c : Company) : Guard := .all [
  r.memberConnection c,
  .check "Einzelrecht und Inhaber gehören zur genau bezeichneten Gesellschaft" (r.ref == c.formation.ref &&
    r.duringMembership.people.contains r.holder && !r.rightId.isEmpty),
  fact unassignableSource "Es handelt sich konkret um ein individuelles Recht aus diesem Gesellschaftsverhältnis"
    r.rightArisesFromThisCompanyRelationship]

def SeparateRight.eligibleException (r : SeparateRight) (c : Company) : Guard := .all [r.bound c,
  r.identifiedKind.checked "Rechtliche Art des konkret geprüften Einzelrechts" [unassignableSource] fun
    | .membershipRight specification => .all [.check "Betroffene personenbezogene Mitgliedschaftsbefugnis ist konkret beschrieben" !specification.isEmpty,
      .deny (fact unassignableSource "Die bezeichnete Mitgliedschaftsbefugnis bleibt dem Gesellschafter persönlich zugeordnet" .yes)]
    | .managementClaim company payable => .all [
      fact managementExceptionSource "Anspruch beruht auf der Geschäftsbesorgung gerade für diese Gesellschaft" company,
      fact managementExceptionSource "Befriedigung dieses konkreten Anspruchs kann unabhängig von Liquidation verlangt werden" payable]
    | .profitClaim confirmed => fact profitExceptionSource "Rechtlich geprüft wird gerade ein Anspruch auf den konkreten Gewinnanteil" confirmed
    | .liquidationClaim confirmed => fact liquidationExceptionSource "Rechtlich geprüft wird ein Anspruch auf das konkret in der Liquidation Zukommende" confirmed]

def SeparateRight.barred (r : SeparateRight) (c : Company) : Guard := .all [r.bound c,
  r.identifiedKind.checked "Tatsächlich geprüftes gesellschaftsbezogenes Mitgliedschaftsrecht oder konkret einschlägiger Anspruch" [unassignableSource] fun
    | .membershipRight specification => .check "Das im Einzelfall nicht übertragbare Mitgliedschaftsrecht ist bezeichnet" !specification.isEmpty
    | .managementClaim company payable =>
      if company == .yes then .deny (fact managementExceptionSource "Dieser Geschäftsbesorgungsanspruch ist außerhalb der Liquidation erfüllbar" payable)
      else if company == .disputed then fact managementExceptionSource "Gesellschaftsbezogene Einordnung des Anspruchs ist streitig" company
      else gap unassignableSource "Eine nicht festgestellte einzelne Anspruchskategorie klärt die Übertragbarkeit des geprüften Rechts noch nicht"
    | .profitClaim confirmed | .liquidationClaim confirmed =>
      if confirmed == .yes then .bottom
      else if confirmed == .disputed then fact unassignableSource "Gesellschaftsbezogene Einordnung des Anspruchs ist streitig" confirmed
      else gap unassignableSource "Eine nicht festgestellte einzelne Anspruchskategorie klärt die Übertragbarkeit des geprüften Rechts noch nicht"]

structure Assignment where
  right : SeparateRight
  acquiredBy : String
  agreement : Occurrence
  validAssignmentOfThisPosition : Evidence := .unknown
  otherLimitationsUnderAssignmentLawExcluded : Evidence := .unknown
  deriving Repr

def Assignment.passesRight (r : Assignment) (c : Company) : Guard := .all [
  r.right.eligibleException c,
  .check "Vorgang bezeichnet wirklich diese Abtretung des ausgenommenen Rechts und einen vom Inhaber verschiedenen Erwerber"
    (!r.acquiredBy.isEmpty && r.acquiredBy != r.right.holder && !r.agreement.name.isEmpty && r.agreement.atTime == r.right.reviewAt),
  r.agreement.observed c.formation.asOf "Tatsächlich maßgebliche Abtretungsvereinbarung ist abgeschlossen" [unassignableSource],
  chronology unassignableSource [c.formation.founded,r.agreement],
  fact unassignableSource "Das konkret bezeichnete Einzelrecht ist wirksam nach § 398 abgetreten worden" r.validAssignmentOfThisPosition,
  fact unassignableSource "Eigenständige Abtretungshindernisse einschließlich §§ 399–400 sind für dieses Recht gesondert geprüft"
    r.otherLimitationsUnderAssignmentLawExcluded]

end GermanLegalLean.BGB.PartnershipSharesAndRights
