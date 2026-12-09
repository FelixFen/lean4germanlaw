import GermanLegalLean.Statutes.BGB.UsufructEstablishmentAndDuties
import GermanLegalLean.Statutes.BGB.OwnershipProtectionAndCoownership

namespace GermanLegalLean.BGB.UsufructTransferAndSpecialCases

open UsufructEstablishmentAndDuties (Usufruct RightEnd)
open PerformanceBreach (Occurrence Record)

abbrev inalienabilitySource := "bgb.1059.1.intransferability"
abbrev exerciseDelegationSource := "bgb.1059.2.exercise-delegation"
abbrev corporateTransferSource := "bgb.1059a.1.1.corporate-transfer-scope"
abbrev universalSource := "bgb.1059a.1.1.1.universal-succession"
abbrev expressExclusionSource := "bgb.1059a.1.1.1.express-exclusion"
abbrev businessSource := "bgb.1059a.1.1.2.business-transfer"
abbrev authorityDeclarationSource := "bgb.1059a.1.2.2.state-authority-declaration"
abbrev authorityBindingSource := "bgb.1059a.1.3.2.binding-declaration"
abbrev authorityDesignatedSource := "bgb.1059a.1.4.2.state-regulation"
abbrev authorityDelegationSource := "bgb.1059a.1.5.2.delegation-to-justice-administration"
abbrev partnershipSource := "bgb.1059a.2.1.capable-partnership"
abbrev attachmentSource := "bgb.1059b.1.no-attachment-pledge-sub-usufruct"
abbrev relationEntrySource := "bgb.1059c.1.1.entry-owner-relation"
abbrev agreementsSource := "bgb.1059c.1.2.agreements-for-and-against"
abbrev noCompensationSource := "bgb.1059c.2.1.no-transfer-compensation"
abbrev tenancySource := "bgb.1059d.1.tenant-and-lessee-cross-reference"
abbrev tenancyEffectsOpenSource := "bgb.1059d.1.tenant-and-lessee-effects-open"
abbrev grantClaimSource := "bgb.1059e.1.claim-to-grant-usufruct"
abbrev collisionSource := "bgb.1060.1.equal-rank-conflicting-use"
abbrev lifeEndSource := "bgb.1061.1.death-of-holder"
abbrev entityEndSource := "bgb.1061.2.end-of-legal-entity"
abbrev accessoriesEndSource := "bgb.1062.1.transactional-release-of-accessories"
abbrev consolidationSource := "bgb.1063.1.1.movable-consolidation"
abbrev preservationSource := "bgb.1063.2.1.legal-interest-in-continuation"
abbrev waiverSource := "bgb.1064.1.movable-waiver-recipient"
abbrev remedySource := "bgb.1065.1.corresponding-ownership-remedies"
abbrev widerRemediesOpenSource := "bgb.1065.1.further-ownership-remedies-open"
abbrev shareUseSource := "bgb.1066.1.1.share-management-and-use"
abbrev dissolutionSource := "bgb.1066.2.1.joint-dissolution-demand"
abbrev substituteShareSource := "bgb.1066.3.1.replacement-of-share"
abbrev consumableTitleSource := "bgb.1067.1.1.title-to-consumables"
abbrev consumableValueSource := "bgb.1067.1.1.value-at-establishment-payable-at-end"
abbrev expertValueSource := "bgb.1067.1.2.expert-valuation-at-own-cost"
abbrev securitySource := "bgb.1067.2.1.security-for-end-value"

private def finding (id : String) (sources : List String) (subject outcome : String)
    (guard : Guard) (time : Option Tick := none) : Branch String :=
  ⟨"usufruct-transfer-" ++ id, sources, subject, outcome, guard, if guard.established then time else none⟩

private def observed (event : Occurrence) (time : Tick) (label : String) (sources : List String) : Guard :=
  .all [.check (label ++ " trägt eine konkrete Ereigniskennung") !event.name.isEmpty,
    event.observed time label sources]

inductive HolderKind where
  | naturalPerson | juridicalPerson | legallyCapablePartnership | outside | unknown | disputed
  deriving BEq, Repr

def HolderKind.eligible : HolderKind → Evidence
  | .juridicalPerson | .legallyCapablePartnership => .yes
  | .naturalPerson | .outside => .no | .unknown => .unknown | .disputed => .disputed

def HolderKind.assessed (supplied expected : HolderKind) : Evidence :=
  match supplied with
  | .unknown => .unknown | .disputed => .disputed
  | known => if known == expected then .yes else .no

structure GrantClaim where
  id : String
  thing : Possession.Thing
  promisedBy : String
  creditor : String
  began : Occurrence
  asOf : Tick
  enforceableGrantClaim : Evidence := .unknown
  deriving Repr

def GrantClaim.scope (c : GrantClaim) (time : Tick) (source : String) : Guard := .all [c.thing.identified,
  .check "Anspruch auf Einräumung, Schuldner, Gläubiger und Bezugspunkt sind konkret bezeichnet"
    (!c.id.isEmpty && !c.promisedBy.isEmpty && !c.creditor.isEmpty && c.promisedBy != c.creditor && time ≤ c.asOf),
  observed c.began time "Begründung des Anspruchs auf Einräumung des Nießbrauchs" [source],
  .fact "Der Anspruch auf Einräumung dieses Nießbrauchs ist für den geprüften Gläubiger gesondert festgestellt"
    c.enforceableGrantClaim [source]]

inductive Interest where
  | right (usufruct : Usufruct)
  | claim (claim : GrantClaim)
  deriving Repr

def Interest.id : Interest → String
  | .right f => f.right | .claim c => c.id

def Interest.thing : Interest → Possession.Thing
  | .right f => f.thing | .claim c => c.thing

def Interest.priorHolder : Interest → String
  | .right f => f.beneficiary | .claim c => c.creditor

def Interest.counterparty : Interest → String
  | .right f => f.owner | .claim c => c.promisedBy

def Interest.asOf : Interest → Tick
  | .right f => f.asOf | .claim c => c.asOf

def Interest.scope (i : Interest) (time : Tick) (source : String) : Guard :=
  match i with
  | .right f => .all [f.earlierConstitution time source, .deny (f.ends.guard
      "Erlöschen des Nießbrauchs vor dem geprüften Übergang" [source] (fun e => .all [
        e.matchesUsufruct f time source, .check "Nießbrauch war schon vor dem Vorgang erloschen" (e.occurrence.atTime < time)]))]
  | .claim c => c.scope time source

def Interest.isRight : Interest → Bool
  | .right _ => true | .claim _ => false

def Interest.isClaim : Interest → Bool := fun i => !i.isRight

def corporateTransferScopeRule (i : Interest) (kind : HolderKind) : Branch String :=
  finding "corporate-transition-scope" [corporateTransferSource] i.id
    "Für die bezeichnete juristische Person oder gleichgestellte rechtsfähige Personengesellschaft gelten die Übertragungswege des § 1059a."
    (.all [i.scope i.asOf corporateTransferSource,
      .fact "Inhaber ist juristische Person oder rechtsfähige Personengesellschaft" kind.eligible [corporateTransferSource]])

def partnershipRule (i : Interest) (kind : HolderKind) : Branch String :=
  finding "partnership-equated" [partnershipSource] i.id
    "Die konkret bezeichnete rechtsfähige Personengesellschaft steht bei dieser Prüfung einer juristischen Person gleich."
    (.all [i.scope i.asOf partnershipSource,
      .fact "Die bezeichnete Inhaberin ist eine rechtsfähige Personengesellschaft"
        (kind.assessed .legallyCapablePartnership) [partnershipSource]])

def grantClaimRule (i : Interest) (kind : HolderKind) : Branch String :=
  finding "claim-for-creation" [grantClaimSource] i.id
    "Für den bezeichneten Anspruch auf Einräumung eines Nießbrauchs gelten §§ 1059a–1059d entsprechend."
    (.all [i.scope i.asOf grantClaimSource,
      .check "Prüfungsgegenstand ist der Anspruch auf Einräumung des Nießbrauchs" i.isClaim,
      .fact "Anspruch steht einer juristischen Person oder einer rechtsfähigen Personengesellschaft zu"
        kind.eligible [grantClaimSource]])

structure UniversalSuccession where
  act : Occurrence
  propertyOf : String
  successor : String
  legalUniversalSuccessionOfAssets : Evidence := .unknown
  interestIncludedInTransferableAssets : Evidence := .unknown
  expresslyExcluded : Evidence := .unknown
  deriving Repr

inductive AuthorityDesignation where
  | byStateGovernment (regulation : String) (valid : Evidence)
  | byJusticeAdministration (delegatingRegulation designationRegulation : String)
      (delegationValid designationValid : Evidence)
  | outside | unknown | disputed
  deriving Repr

def AuthorityDesignation.valid : AuthorityDesignation → Guard
  | .byStateGovernment regulation valid => .all [
      .check "Rechtsverordnung der Landesregierung ist bezeichnet" !regulation.isEmpty,
      .fact "Rechtsverordnung bestimmt die bezeichnete Behörde wirksam" valid [authorityDesignatedSource]]
  | .byJusticeAdministration delegating designation delegationValid designationValid => .all [
      .check "Ermächtigungsübertragung und wirksame Behördenbestimmung durch die Landesjustizverwaltung sind konkret identifiziert"
        (!delegating.isEmpty && !designation.isEmpty),
      .fact "Landesregierung hat die Ermächtigung durch Rechtsverordnung auf die Landesjustizverwaltung übertragen"
        delegationValid [authorityDelegationSource],
      .fact "Die Landesjustizverwaltung hat die zuständige Behörde aufgrund der Ermächtigung bestimmt"
        designationValid [authorityDesignatedSource]]
  | .outside => .bottom
  | .unknown => .fact "Zuständige Landesbehörde ist normgemäß bestimmt" .unknown [authorityDesignatedSource]
  | .disputed => .fact "Zuständige Landesbehörde ist normgemäß bestimmt" .disputed [authorityDesignatedSource]

structure AuthorityDetermination where
  pronounced : Occurrence
  state : String
  authority : String
  businessTransfer : String
  business : String
  interest : String
  predecessor : String
  successor : String
  designation : AuthorityDesignation
  legallyOperativeDeclaration : Evidence := .unknown
  suitabilityEstablished : Evidence := .unknown
  deriving Repr

inductive BusinessExtent where
  | undertaking | part | outside | unknown | disputed
  deriving Repr

def BusinessExtent.qualifies : BusinessExtent → Evidence
  | .undertaking | .part => .yes | .outside => .no | .unknown => .unknown | .disputed => .disputed

structure BusinessSuccession where
  business : String
  transferId : String
  extent : BusinessExtent
  state : String
  predecessorOperatedBusiness : Evidence := .unknown
  businessTransferredToRecipient : Evidence := .unknown
  order : Record AuthorityDetermination := {}
  interestsParticularEffectiveDisposal : Evidence := .unknown
  deriving Repr

inductive TransitionMechanism where
  | universal (fact : UniversalSuccession)
  | business (fact : BusinessSuccession)
  | other | unknown | disputed
  deriving Repr

structure Transition where
  interest : Interest
  holderKind : HolderKind
  incoming : String
  event : Occurrence
  mechanism : TransitionMechanism
  positionAvailableAtTransition : Evidence := .unknown
  deriving Repr

def Transition.base (f : Transition) (source : String) : Guard := .all [
  f.interest.scope f.event.atTime source,
  observed f.event f.interest.asOf "Bezeichneter Übergang oder Übertragungsvorgang" [source],
  .check "Bisheriger Inhaber und neuer Beteiligter sind verschieden und konkret bezeichnet"
    (!f.incoming.isEmpty && f.incoming != f.interest.priorHolder),
  .fact "Das konkrete Recht oder der Anspruch war bei diesem Übergang als übergangsfähige Position vorhanden"
    f.positionAvailableAtTransition [source],
  .fact "Bisheriger Inhaber ist juristische Person oder rechtsfähige Personengesellschaft"
    f.holderKind.eligible [corporateTransferSource]]

def UniversalSuccession.matchesTransition (a : UniversalSuccession) (f : Transition) : Guard := .all [
  f.base universalSource,
  observed a.act f.interest.asOf "Vermögensübergang durch Gesamtrechtsnachfolge" [universalSource],
  .check "Gesamtrechtsnachfolge betrifft gerade diesen Vorgang mit denselben Beteiligten zu derselben Zeit"
    (a.act.name == f.event.name && a.act.atTime == f.event.atTime &&
      a.propertyOf == f.interest.priorHolder && a.successor == f.incoming),
  .fact "Vermögen der konkret bezeichneten Person geht auf den beurteilten Rechtsnachfolger im Wege der Gesamtrechtsnachfolge über"
    a.legalUniversalSuccessionOfAssets [universalSource],
  .fact "Recht oder Einräumungsanspruch gehört zu den bestehenden Positionen dieser Vermögensnachfolge"
    a.interestIncludedInTransferableAssets [universalSource]]

def Transition.universal (f : Transition) (excluded : Bool) : Guard :=
  match f.mechanism with
  | .universal a => .all [a.matchesTransition f,
    let exclusion := Guard.fact "Übergang gerade dieser Rechtsposition ist ausdrücklich ausgeschlossen"
      a.expresslyExcluded [expressExclusionSource]
    if excluded then exclusion else .deny exclusion]
  | .unknown => .fact "Rechtlicher Übergang im Wege der Gesamtrechtsnachfolge" .unknown [universalSource]
  | .disputed => .fact "Rechtlicher Übergang im Wege der Gesamtrechtsnachfolge" .disputed [universalSource]
  | _ => .bottom

def universalTransitionRule (f : Transition) (excluded : Bool) : Branch String :=
  let source := if excluded then expressExclusionSource else universalSource
  finding (if excluded then "universal-transition-excluded" else "universal-transition") [source] f.interest.id
    (if excluded then "Der Übergang dieser Position ist ausdrücklich ausgeschlossen."
      else s!"Die bezeichnete Rechtsposition geht in der Gesamtrechtsnachfolge auf {f.incoming} über.")
    (f.universal excluded) (some f.event.atTime)

def AuthorityDetermination.scope (d : AuthorityDetermination) (f : Transition) (b : BusinessSuccession) : Guard := .all [
  observed d.pronounced f.interest.asOf "Erklärung der zuständigen Landesbehörde" [authorityDeclarationSource],
  .check "Behörde, Land, Vorgang, Unternehmen, Rechtsposition und Personen sind richtig zugeordnet"
    (!d.authority.isEmpty && !d.state.isEmpty && d.state == b.state && d.businessTransfer == b.transferId &&
      d.business == b.business && d.interest == f.interest.id && d.predecessor == f.interest.priorHolder &&
      d.successor == f.incoming),
  d.designation.valid,
  .fact "Erklärung betrifft die in § 1059a Abs. 1 Satz 1 Nummer 2 genannten Voraussetzungen und ist gerichtlich wie behördlich wirksam"
    d.legallyOperativeDeclaration [authorityDeclarationSource]]

def Transition.businessSubject (f : Transition) (b : BusinessSuccession) : Guard := .all [
  f.interest.scope f.event.atTime authorityDeclarationSource,
  .check "Konkretes Unternehmen und Übertragungsvorgang sind bestimmt" (!b.business.isEmpty && !b.transferId.isEmpty),
  .fact "Inhaberin ist juristische Person oder gleichgestellte rechtsfähige Personengesellschaft"
    f.holderKind.eligible [corporateTransferSource]]

def Transition.authority (f : Transition) (source : String) (additional : AuthorityDetermination → Guard) : Guard :=
  match f.mechanism with
  | .business b => .all [f.businessSubject b,
      b.order.guard "Feststellung der für dieses Unternehmen und diese Rechtsposition zuständigen Behörde" [source]
        (fun d => .all [d.scope f b, additional d])]
  | .unknown => .fact "Übertragung eines Unternehmens oder Unternehmensteils mit der dazugehörigen Feststellung" .unknown [source]
  | .disputed => .fact "Übertragung eines Unternehmens oder Unternehmensteils mit der dazugehörigen Feststellung" .disputed [source]
  | _ => .bottom

def authorityFindingRule (f : Transition) (suitable : Bool) : Branch String :=
  let source := authorityDeclarationSource
  finding (if suitable then "authority-affirmative-finding" else "authority-negative-finding") [source] f.interest.id
    (if suitable then "Die zuständige Landesbehörde hat die Eignung für das bezeichnete Unternehmen oder den bezeichneten Teil festgestellt."
      else "Die zuständige Landesbehörde hat die Eignung für das bezeichnete Unternehmen oder den bezeichneten Teil verneint.")
    (f.authority source fun a =>
      let proved := Guard.fact "Erklärung bestätigt die konkreten Voraussetzungen einschließlich Eignung für die Unternehmenszwecke"
        a.suitabilityEstablished [source]
      if suitable then proved else .deny proved)

def authorityBindingRule (f : Transition) : Branch String :=
  finding "authority-binds-courts-and-administrations" [authorityBindingSource] f.interest.id
    "Die maßgebliche Erklärung der zuständigen Landesbehörde bindet die Gerichte und Verwaltungsbehörden im bezeichneten Umfang."
    (f.authority authorityBindingSource fun a =>
      .fact "Der Inhalt der Erklärung ist festgestellt" (match a.suitabilityEstablished with
        | .yes | .no => .yes | .unknown => .unknown | .disputed => .disputed) [authorityBindingSource])

def authorityDesignationRule (f : Transition) (delegated : Bool) : Branch String :=
  let source := if delegated then authorityDelegationSource else authorityDesignatedSource
  finding (if delegated then "authority-delegation-by-regulation" else "authority-designation-by-regulation")
    [source] f.interest.id
    (if delegated then "Die Ermächtigung zur Bestimmung der Behörde wurde auf die Landesjustizverwaltung übertragen."
      else "Die zuständige Landesbehörde ist nach Maßgabe der einschlägigen Rechtsverordnungen bestimmt.")
    (f.authority source fun a => if delegated then .check "Bestimmung beruht auf einer Ermächtigungsübertragung" (match a.designation with
      | .byJusticeAdministration _ _ _ _ => true | _ => false) else .top)

def Transition.business (f : Transition) : Guard :=
  match f.mechanism with
  | .business b => .all [f.base businessSource,
      .fact "Übertragung betrifft ein Unternehmen oder einen Unternehmensteil" b.extent.qualifies [businessSource],
      .fact "Bisherige juristische Person oder gleichgestellte Gesellschaft betrieb das konkret bezeichnete Unternehmen"
        b.predecessorOperatedBusiness [businessSource],
      .fact "Der bezeichnete Betrieb oder Betriebsteil wurde auf diese Person übertragen"
        b.businessTransferredToRecipient [businessSource],
      f.authority businessSource (fun d => .all [
        if d.pronounced.atTime ≤ f.event.atTime then
          observed d.pronounced f.event.atTime "Behördliche Erklärung liegt bei der Übertragung vor" [businessSource]
        else .fact "Mögliche rechtliche Wirkung der späteren Erklärung zum vorangegangenen Übertragungszeitpunkt"
          .unknown [businessSource],
        .fact "Erklärung bestätigt Voraussetzungen einschließlich Eignung für dieses Unternehmen"
          d.suitabilityEstablished [authorityDeclarationSource]]),
      .fact "Die erforderlichen Handlungen oder Registervorgänge für die Übertragung gerade dieser Rechtsposition sind wirksam erfolgt"
        b.interestsParticularEffectiveDisposal [businessSource]]
  | .unknown => .fact "Abgeschlossene Übertragung des konkreten Unternehmens oder Unternehmensteils" .unknown [businessSource]
  | .disputed => .fact "Abgeschlossene Übertragung des konkreten Unternehmens oder Unternehmensteils" .disputed [businessSource]
  | _ => .bottom

def businessTransitionRule (f : Transition) : Branch String :=
  finding "business-transition" [businessSource] f.interest.id
    s!"Die Übertragung der für die Zwecke dieses Unternehmens geeigneten Rechtsposition auf {f.incoming} ist im bezeichneten Weg gestützt."
    f.business (some f.event.atTime)

def Transition.effective (f : Transition) : Guard := .any [f.universal false, f.business]

def rightIntransferabilityRule (f : Transition) : Branch String :=
  finding "right-intransferable-in-tested-route" [inalienabilitySource] f.interest.id
    "Der Nießbrauch ist im geprüften Weg nach §§ 1059–1059a unübertragbar."
    (.all [f.interest.scope f.event.atTime inalienabilitySource,
      .check "Betroffen ist der bereits entstandene Nießbrauch" f.interest.isRight,
      observed f.event f.interest.asOf "Geprüfter Übertragungsversuch" [inalienabilitySource],
      .any [.deny (.fact "Gesetzlicher Sonderweg für juristische Person oder rechtsfähige Personengesellschaft ist eröffnet"
          f.holderKind.eligible [corporateTransferSource]),
        .deny f.effective]]) (some f.event.atTime)

structure ExerciseDelegation where
  usufruct : Usufruct
  other : String
  arrangement : Occurrence
  onlyExercise : Evidence := .unknown
  deriving Repr

def exerciseDelegationRule (f : ExerciseDelegation) : Branch String :=
  finding "exercise-delegation" [exerciseDelegationSource] f.usufruct.right
    s!"Die konkret bezeichnete Überlassung der Ausübung an {f.other} ist im Rahmen des § 1059 Satz 2 möglich."
    (.all [f.usufruct.activeAt f.arrangement.atTime exerciseDelegationSource,
      observed f.arrangement f.usufruct.asOf "Geprüfte Überlassung der Ausübung" [exerciseDelegationSource],
      .check "Anderer Ausübender ist konkret bezeichnet" (!f.other.isEmpty && f.other != f.usufruct.beneficiary),
      .fact "Vereinbarung betrifft ausschließlich die Ausübung des Nießbrauchs" f.onlyExercise [exerciseDelegationSource]])
    (some f.arrangement.atTime)

inductive EncumbranceRequest where
  | attachment | pledge | additionalUsufruct
  deriving Repr

def EncumbranceRequest.id : EncumbranceRequest → String
  | .attachment => "attachment" | .pledge => "pledge" | .additionalUsufruct => "sub-usufruct"

def EncumbranceRequest.label : EncumbranceRequest → String
  | .attachment => "Pfändung" | .pledge => "Verpfändung" | .additionalUsufruct => "Belastung mit einem weiteren Nießbrauch"

structure SpecialTransferBurden where
  interest : Interest
  holderKind : HolderKind
  request : EncumbranceRequest
  soughtUnder1059a : Evidence := .unknown
  deriving Repr

def protectedFromEncumbranceRule (f : SpecialTransferBurden) : Branch String :=
  finding ("special-transfer-bar-" ++ f.request.id) [attachmentSource] f.interest.id
    s!"§ 1059a eröffnet für diese Position keine {f.request.label}."
    (.all [f.interest.scope f.interest.asOf attachmentSource,
      .fact "§ 1059a ist die konkret in Anspruch genommene Grundlage für diese Belastung oder Pfändung"
        f.soughtUnder1059a [attachmentSource],
      .fact "Sonderregime der juristischen Person oder rechtsfähigen Personengesellschaft ist einschlägig"
        f.holderKind.eligible [attachmentSource]])

structure ExistingOwnerRelation where
  id : String
  interest : String
  counterparty : String
  previous : String
  positionExists : Evidence := .unknown
  pertainsToThisUsufructRelationship : Evidence := .unknown
  deriving Repr

def ExistingOwnerRelation.scope (r : ExistingOwnerRelation) (f : Transition) (source : String) : Guard := .all [
  f.effective,
  .check "Bestehendes Recht oder bestehende Pflicht ist demselben rechtlich maßgeblichen Verhältnis zugeordnet"
    (!r.id.isEmpty && r.interest == f.interest.id && r.counterparty == f.interest.counterparty && r.previous == f.interest.priorHolder),
  .fact "Bezeichnete Position bestand im Übergangszeitpunkt" r.positionExists [source],
  .fact "Die Position ist inhaltlich mit dem konkreten Nießbrauchsverhältnis verbunden"
    r.pertainsToThisUsufructRelationship [source]]

def relationEntryRule (f : Transition) (r : ExistingOwnerRelation) : Branch String :=
  finding "entry-into-owner-relationship" [relationEntrySource] r.id
    s!"{f.incoming} tritt für die bezeichnete Rechtsposition gegenüber {r.counterparty} an die Stelle des bisherigen Berechtigten."
    (r.scope f relationEntrySource) (some f.event.atTime)

structure AgreementAboutOwnerRelation where
  relation : ExistingOwnerRelation
  conclusion : Occurrence
  betweenOwnerAndOldHolder : Evidence := .unknown
  appliesToThisPosition : Evidence := .unknown
  deriving Repr

def successorAgreementRule (f : Transition) (a : AgreementAboutOwnerRelation) : Branch String :=
  let source := agreementsSource
  finding "agreement-for-and-against-successor" [source] a.relation.id
    s!"Die bezeichnete Vereinbarung über die bestehende Position wirkt für und gegen {f.incoming}."
    (.all [a.relation.scope f source,
      observed a.conclusion f.event.atTime "Vereinbarung der bisherigen Parteien" [source],
      .fact "Die Vereinbarung wurde im maßgeblichen Verhältnis zwischen Gegenpartei und bisherigem Berechtigten getroffen"
        a.betweenOwnerAndOldHolder [source],
      .fact "Vereinbarung betrifft gerade das bezeichnete bestehende Recht oder die bezeichnete Pflicht"
        a.appliesToThisPosition [source]]) (some f.event.atTime)

inductive CompensationRole where
  | owner | otherInRemHolder (right : String) (actuallyHoldsRight : Evidence) | outside | unknown
  deriving Repr

structure TransferCompensation where
  claimant : String
  role : CompensationRole
  claimedFromTransitionAlone : Evidence := .unknown
  deriving Repr

def noTransitionCompensationRule (f : Transition) (c : TransferCompensation) : Branch String :=
  let source := noCompensationSource
  finding "no-compensation-for-transfer-itself" [source] f.interest.id
    s!"Der Übergang als solcher begründet für {c.claimant} keinen Entschädigungsanspruch."
    (.all [f.effective,
      match c.role with
      | .owner => .check "Anspruchsteller ist der bezeichnete Eigentümer" (c.claimant == f.interest.counterparty)
      | .otherInRemHolder right present => .all [
          .check "Dinglich Berechtigter und das Recht an dieser Sache sind bestimmt" (!c.claimant.isEmpty && !right.isEmpty),
          .fact "Der bezeichneten Person steht tatsächlich ein sonstiges dingliches Recht an der Sache zu" present [source]]
      | .outside => .bottom | .unknown => .fact "Antragsteller ist dinglich Berechtigter" .unknown [source],
      .fact "Die geltend gemachte Entschädigung wird gerade aus dem Übergang als solchem hergeleitet"
        c.claimedFromTransitionAlone [source]])

inductive TenantRelationKind where
  | lease | tenancy | outside | unknown | disputed
  deriving Repr

def TenantRelationKind.qualifies : TenantRelationKind → Evidence
  | .lease | .tenancy => .yes | .outside => .no | .unknown => .unknown | .disputed => .disputed

structure TenantRelation where
  id : String
  subject : String
  grantedBy : String
  other : String
  conclusion : Occurrence
  kind : TenantRelationKind
  validAndOverlastingUsufruct : Evidence := .unknown
  deriving Repr

def TenantRelation.scope (a : TenantRelation) (f : Transition) : Guard := .all [f.business,
  f.interest.thing.isKind .land tenancySource,
  observed a.conclusion f.event.atTime "Abschluss des Miet- oder Pachtverhältnisses" [tenancySource],
  .check "Vertrag bezeichnet dasselbe Grundstück, bisherigen Berechtigten und einen anderen Vertragspartner"
    (!a.id.isEmpty && a.subject == f.interest.thing.id && a.grantedBy == f.interest.priorHolder &&
      !a.other.isEmpty && a.other != a.grantedBy),
  .fact "Vertrag ist Miete oder Pacht" a.kind.qualifies [tenancySource],
  .fact "Wirksames Miet- oder Pachtverhältnis wurde über die Dauer des Nießbrauchs hinaus geschlossen"
    a.validAndOverlastingUsufruct [tenancySource]]

def tenancyTransitionRule (f : Transition) (a : TenantRelation) : Branch String :=
  finding "tenant-cross-reference" [tenancySource] a.id
    "Nach der bezeichneten Übertragung sind §§ 566–566e, 567a und 567b auf das überdauernde Miet- oder Pachtverhältnis entsprechend anzuwenden."
    (a.scope f) (some f.event.atTime)

def tenancyTransitionEffectsRule (f : Transition) (a : TenantRelation) : Branch String :=
  finding "tenant-derived-effects-open" [tenancyEffectsOpenSource] a.id
    "Vertragsübergang, Sicherheiten, Zahlungen und weitere Rechtsfolgen aus der Verweisung sind für diesen Sachverhalt einzeln zuzuordnen."
    (.all [a.scope f, .fact "Konkrete entsprechende Einzelwirkungen für dieses überdauernde Nutzungsverhältnis"
      .unknown [tenancyEffectsOpenSource]])

inductive ExerciseOverlap where
  | impossible | partiallyIncompatible | compatible | unknown | disputed
  deriving Repr

def ExerciseOverlap.relevant : ExerciseOverlap → Evidence
  | .impossible | .partiallyIncompatible => .yes | .compatible => .no | .unknown => .unknown | .disputed => .disputed

structure ConcurrentUseRights where
  usufruct : Usufruct
  otherRight : String
  otherThing : String
  otherHolder : String
  otherIsEstablishedUseRight : Evidence := .unknown
  equalRank : Evidence := .unknown
  overlap : ExerciseOverlap := .unknown
  affectedSegment : String
  applicant : String
  proposedUseRegulation : String
  equitableToAllConcerned : Evidence := .unknown
  deriving Repr

def concurrentRightsRule (f : ConcurrentUseRights) : Branch String :=
  finding "equal-rank-conflicting-use" [collisionSource] f.affectedSegment
    s!"{f.applicant} kann im bezeichneten Umfang eine den Interessen aller Berechtigten nach billigem Ermessen entsprechende Regelung der Ausübung verlangen."
    (.all [f.usufruct.activeAt f.usufruct.asOf collisionSource,
      .check "Zwei getrennte Nutzungsrechte betreffen dieselbe Sache und einen konkret bezeichneten Nutzungsumfang"
        (!f.otherRight.isEmpty && f.otherRight != f.usufruct.right && f.otherThing == f.usufruct.thing.id &&
          !f.otherHolder.isEmpty && !f.affectedSegment.isEmpty),
      .fact "Das andere Recht ist ein wirksames Nutzungsrecht an dieser Sache" f.otherIsEstablishedUseRight [collisionSource],
      .fact "Die konkreten Rechte haben gleichen Rang" f.equalRank [collisionSource],
      .fact "Beide Rechte können im bezeichneten Umfang nicht oder nur teilweise nebeneinander ausgeübt werden"
        f.overlap.relevant [collisionSource],
      .check "Verlangender ist aus einem der bezeichneten Rechte berechtigt und die Regelung ist konkret benannt"
        ((f.applicant == f.usufruct.beneficiary || f.applicant == f.otherHolder) && !f.proposedUseRegulation.isEmpty),
      .fact "Die bezeichnete Regelung entspricht den Interessen aller Berechtigten nach billigem Ermessen"
        f.equitableToAllConcerned [collisionSource]])

structure HolderCeasing where
  usufruct : Usufruct
  kind : HolderKind
  deceasedOrEnded : String
  event : Occurrence
  legallyEffectiveDeathOrEnd : Evidence := .unknown
  continuingTransfer : Record Transition := {}
  deriving Repr

def HolderCeasing.scope (f : HolderCeasing) (entity : Bool) (source : String) : Guard :=
  let relevant := if entity then f.kind.eligible else f.kind.assessed .naturalPerson
  .all [f.usufruct.earlierConstitution f.event.atTime source,
    observed f.event f.usufruct.asOf "Tod oder rechtliches Ende des bisherigen Inhabers" [source],
    .check "Ereignis betrifft gerade die bisherige Person des bezeichneten Nießbrauchs"
      (f.deceasedOrEnded == f.usufruct.beneficiary && f.usufruct.began.atTime < f.event.atTime),
    .fact "Die Person fällt in die für diesen Erlöschensgrund maßgebliche Inhabergruppe" relevant [source],
    .fact "Der Tod einer natürlichen Person oder das rechtliche Ende des Rechtsträgers ist festgestellt"
      f.legallyEffectiveDeathOrEnd [source],
    .deny (f.usufruct.ends.guard "Nießbrauch erlosch schon unabhängig von diesem Inhaberereignis" [source] (fun e =>
      .all [e.matchesUsufruct f.usufruct f.event.atTime source,
        .check "Ein anderer Erlöschensgrund trat schon vor diesem Ereignis ein" (e.occurrence.atTime < f.event.atTime)]))]

def HolderCeasing.continuing (f : HolderCeasing) : Guard :=
  f.continuingTransfer.guard "Recht wurde vorher oder mit diesem Ereignis wirksam auf einen Rechtsnachfolger übertragen"
    [universalSource] fun t => .all [t.effective,
      .check "Übergegangene oder übertragene Rechtsposition ist genau dieser bereits entstandene Nießbrauch desselben bisherigen Inhabers"
        (t.interest.isRight && t.interest.id == f.usufruct.right && t.interest.thing.id == f.usufruct.thing.id &&
          t.interest.priorHolder == f.usufruct.beneficiary),
      if t.event.atTime == f.event.atTime then
        .fact "Übertragung und Ende sind demselben rechtlichen Ereignis zugeordnet"
          (if t.event.name == f.event.name then .yes else .unknown) [universalSource]
      else .check "Übertragung war bereits vor dem rechtlichen Ende durchgeführt" (t.event.atTime < f.event.atTime)]

def holderCeasingRule (f : HolderCeasing) (entity : Bool) : Branch String :=
  let source := if entity then entityEndSource else lifeEndSource
  finding (if entity then "ends-with-entity" else "ends-with-death") [source] f.usufruct.right
    (if entity then "Der Nießbrauch erlischt mit dem rechtlichen Ende seines Rechtsträgers."
      else "Der Nießbrauch erlischt mit dem Tod der bisherigen natürlichen Person des Nießbrauchers.")
    (.all [f.scope entity source, if entity then .deny f.continuing else .top]) (some f.event.atTime)

def continuationAfterEntityEndRule (f : HolderCeasing) : Branch String :=
  finding "continues-despite-previous-entity-end" [entityEndSource, universalSource] f.usufruct.right
    "Der Nießbrauch besteht aufgrund der nachgewiesenen Übertragung auf den neuen Inhaber trotz Ende des bisherigen Rechtsträgers fort."
    (.all [f.scope true entityEndSource, f.continuing]) (some f.event.atTime)

inductive ScopeOfLandRelease where
  | includesAccessory | excludesAccessory | doubtAfterInterpretation | unknown | disputed
  deriving Repr

def ScopeOfLandRelease.covers : ScopeOfLandRelease → Evidence
  | .includesAccessory | .doubtAfterInterpretation => .yes
  | .excludesAccessory => .no | .unknown => .unknown | .disputed => .disputed

structure AccessoryRelease where
  landUsufruct : Usufruct
  release : LandRegisterTransactions.ReleaseFacts
  accessoryRight : Usufruct
  relatedAccessoryOfLand : Evidence := .unknown
  extent : ScopeOfLandRelease := .unknown
  lawfulAndEffectiveConsideringThirdRights : Evidence := .unknown
  deriving Repr

def accessoryReleaseRule (f : AccessoryRelease) : Branch String :=
  let source := accessoriesEndSource
  let r := f.release
  let land := f.landUsufruct
  let accessory := f.accessoryRight
  let linked := match r.completion with
    | none => Guard.fact "Der Vollzug der rechtsgeschäftlichen Aufhebung ist zeitlich bestimmt" .unknown [source]
    | some time => .all [land.earlierConstitution time source, accessory.activeAt time source]
  finding "accessory-release" [source, LandRegisterTransactions.releaseSource] accessory.right
    "Die rechtsgeschäftliche Aufhebung des Grundstücksnießbrauchs erstreckt sich im geprüften Umfang auf den Nießbrauch am bezeichneten Zubehör."
    (.all [land.thing.isKind .land source, accessory.thing.isKind .movable source,
      .check "Grundbuchvorgang betrifft denselben Grundstücksnießbrauch, dessen Berechtigten und die konkret zugeordnete Zubehörposition"
        (r.right == land.right && r.matter.parcel == land.thing.id && r.matter.holder == land.beneficiary &&
          r.matter.other == land.owner && r.matter.asOf == land.asOf && accessory.asOf == land.asOf &&
          accessory.right != land.right && accessory.beneficiary == land.beneficiary),
      (LandRegisterTransactions.releaseRule r).guard, linked,
      .fact "Die konkrete Aufhebung ist auch im Hinblick auf einschlägige Drittrechte rechtswirksam"
        f.lawfulAndEffectiveConsideringThirdRights [source],
      .fact "Die bewegliche Sache ist Zubehör des Grundstücks und vom akzessorischen Nießbrauch erfasst"
        f.relatedAccessoryOfLand [source],
      .fact "Erstreckung folgt aus der Erklärung oder dem nach Auslegung verbleibenden Zweifel"
        f.extent.covers [source]]) r.completion

structure Consolidation where
  usufruct : Usufruct
  event : Occurrence
  concurrentOwnerAndHolder : String
  sameMovableOwnership : Evidence := .unknown
  scopeOfInterest : String
  legalInterestInContinuation : Evidence := .unknown
  deriving Repr

def Consolidation.base (f : Consolidation) : Guard := .all [
  f.usufruct.earlierConstitution f.event.atTime consolidationSource,
  f.usufruct.thing.isKind .movable consolidationSource,
  observed f.event f.usufruct.asOf "Zusammentreffen von Eigentum und Nießbrauch" [consolidationSource],
  .check "Dieselbe Person und der betroffene Rechtsumfang sind bezeichnet"
    (f.concurrentOwnerAndHolder == f.usufruct.beneficiary && !f.scopeOfInterest.isEmpty),
  .fact "Die Person erlangt Eigentum derselben beweglichen Sache bei bestehendem Nießbrauch in diesem Umfang"
    f.sameMovableOwnership [consolidationSource]]

def consolidationRule (f : Consolidation) (preserved : Bool) : Branch String :=
  let source := if preserved then preservationSource else consolidationSource
  let interest := Guard.fact "Eigentümer hat im konkret abgegrenzten Umfang ein rechtliches Interesse am Fortbestand"
    f.legalInterestInContinuation [preservationSource]
  finding (if preserved then "consolidation-interest-preserves" else "consolidation-ends-right") [source]
    f.scopeOfInterest (if preserved then "Der Nießbrauch gilt im Umfang des belegten Fortbestandsinteresses als nicht erloschen."
      else "Der Nießbrauch erlischt durch Zusammentreffen mit dem Eigentum an dieser beweglichen Sache.")
    (.all [f.base, if preserved then interest else .deny interest]) (some f.event.atTime)

structure MovableWaiver where
  usufruct : Usufruct
  declaration : Occurrence
  recipient : String
  grantor : String
  sameOwnerVerified : Evidence := .unknown
  sameGrantorVerified : Evidence := .unknown
  expressesGivingUpThisRight : Evidence := .unknown
  legalReceiptByRecipient : Evidence := .unknown
  deriving Repr

def MovableWaiver.priorTermination (f : MovableWaiver) : Guard :=
  let u := f.usufruct
  let source := waiverSource
  u.ends.guard "Ende des Nießbrauchs vor der geprüften Aufgabeerklärung" [source] fun e => .all [
    e.matchesUsufruct u f.declaration.atTime source,
    if e.occurrence.atTime < f.declaration.atTime then .top
    else if e.occurrence.name == f.declaration.name then .bottom
    else .fact "Zeitliche Reihenfolge des anderen Erlöschensereignisses und der Aufgabeerklärung"
      .unknown [source]]

def movableWaiverRule (f : MovableWaiver) : Branch String :=
  let source := waiverSource
  let u := f.usufruct
  let addressedToOwner := if f.recipient.isEmpty then
      Guard.fact "Der Empfänger der Erklärung ist als Eigentümer zuzuordnen" .unknown [source]
    else .all [.check "Empfänger ist der bezeichnete Eigentümer" (f.recipient == u.owner),
      .fact "Empfänger ist im maßgeblichen Zeitpunkt Eigentümer dieser Sache" f.sameOwnerVerified [source]]
  let addressedToGrantor := if f.grantor.isEmpty || f.recipient.isEmpty then
      Guard.fact "Der Empfänger der Erklärung ist als Besteller zuzuordnen" .unknown [source]
    else .all [.check "Empfänger ist der bezeichnete Besteller" (f.recipient == f.grantor),
      .fact "Empfänger ist der Besteller gerade dieses Nießbrauchs" f.sameGrantorVerified [source]]
  finding "waiver-on-movable" [source] u.right
    "Der bezeichnete Nießbrauch an der beweglichen Sache wird durch die wirksame Aufgabeerklärung aufgehoben."
    (.all [u.earlierConstitution f.declaration.atTime source, .deny f.priorTermination, u.thing.isKind .movable source,
      observed f.declaration u.asOf "Wirksamwerden der Aufgabeerklärung gegenüber dem Empfänger" [source],
      .fact "Die Erklärung stammt vom Nießbraucher und gibt gerade dieses Recht auf" f.expressesGivingUpThisRight [source],
      .fact "Aufgabeerklärung ist dem genannten Empfänger rechtlich zugegangen" f.legalReceiptByRecipient [source],
      .any [addressedToOwner, addressedToGrantor]])
    (some f.declaration.atTime)

structure InterferenceWithUse where
  usufruct : Usufruct
  condition : OwnershipProtectionAndCoownership.Interference
  legallyImpairsThisUsufruct : Evidence := .unknown
  deriving Repr

def correspondingInterferenceRule (f : InterferenceWithUse) (relief : OwnershipProtectionAndCoownership.Relief) : Branch String :=
  let q := f.condition
  let source := remedySource
  let endpoint := match relief with
    | .remove => Guard.fact "Beeinträchtigung des konkreten Nießbrauchs besteht im Bewertungszeitpunkt fort" q.currentlyPersists [source]
    | .prevent => q.futureRisk.guard
  let restricted := q.tolerance relief
  finding (if relief == .remove then "corresponding-removal" else "corresponding-injunction")
    [source, relief.source, OwnershipProtectionAndCoownership.toleranceSource] f.usufruct.right
    s!"{f.usufruct.beneficiary} kann entsprechend § 1004 {relief.label} der Beeinträchtigung des Nießbrauchs verlangen."
    (.all [f.usufruct.activeAt q.asOf source,
      .check "Die entsprechende Abwehr betrifft exakt den Nießbraucher, die Sache und den benannten Dritten"
        (q.property.thing.id == f.usufruct.thing.id && q.property.owner == f.usufruct.beneficiary &&
          !q.respondent.isEmpty && q.respondent != f.usufruct.beneficiary && !q.id.isEmpty && !q.part.isEmpty),
      .fact "Die Einwirkung beeinträchtigt gerade das wirksame Recht des Nießbrauchers"
        f.legallyImpairsThisUsufruct [source],
      .fact "Beeinträchtigung erfasst eine andere Einwirkung als Entziehung oder Vorenthaltung des Besitzes"
        q.kind.otherThanLoss [source],
      .fact "Der Gegner ist für die konkrete Einwirkung als Störer verantwortlich" q.attributableAsInterferer [source],
      endpoint, .deny restricted])

structure UsePossessionRecovery where
  usufruct : Usufruct
  currentPossessor : String
  subject : String
  holdsThingInFact : Evidence := .unknown
  legallyImpairsUseRight : Evidence := .unknown
  rightAgainstUsufructuary : Evidence := .unknown
  analogousConditionsForDelivery : Evidence := .unknown
  deriving Repr

def correspondingRecoveryRule (f : UsePossessionRecovery) : Branch String :=
  finding "corresponding-delivery" [remedySource] f.usufruct.right
    s!"{f.usufruct.beneficiary} kann in der bezeichneten Besitzlage entsprechend §§ 985–986 Herausgabe verlangen."
    (.all [f.usufruct.activeAt f.usufruct.asOf remedySource,
      .check "Besitzer, Nießbraucher und Gegenstand der Herausgabe sind konkret zugeordnet"
        (!f.currentPossessor.isEmpty && f.currentPossessor != f.usufruct.beneficiary && f.subject == f.usufruct.thing.id),
      .fact "Der Anspruchsgegner ist Besitzer dieser Sache" f.holdsThingInFact [remedySource],
      .fact "Dieser Besitz beeinträchtigt das konkret bezeichnete Nutzungsrecht"
        f.legallyImpairsUseRight [remedySource],
      .deny (.fact "Dem Gegner steht gegenüber dem Nießbraucher ein Besitzrecht zu" f.rightAgainstUsufructuary [remedySource]),
      .fact "Weitere den §§ 985–986 entsprechende Voraussetzungen dieser Leistungsrichtung sind festgestellt"
        f.analogousConditionsForDelivery [remedySource]])

def furtherUseRemediesRule (u : Usufruct) (impairment : Evidence) (proposedClaim : String) : Branch String :=
  finding "further-corresponding-remedies-open" [widerRemediesOpenSource] u.right
    "Weitere Ansprüche aus Eigentumsbeeinträchtigung werden über § 1065 entsprechend geprüft; die konkrete weitere Zuordnung bleibt offen."
    (.all [u.activeAt u.asOf widerRemediesOpenSource,
      .check "Geprüfter weiterer Ansatz ist konkret bezeichnet" !proposedClaim.isEmpty,
      .fact "Das bezeichnete Recht des Nießbrauchers wird durch den Vorgang beeinträchtigt" impairment [widerRemediesOpenSource],
      .fact "Zuordnung der weiteren Beeinträchtigungsfolge in entsprechender Anwendung" .unknown [widerRemediesOpenSource]])

structure ShareUsufruct where
  usufruct : Usufruct
  ownership : OwnershipProtectionAndCoownership.FractionalOwnership
  share : String
  coowner : String
  constitutedPreciselyOnShare : Evidence := .unknown
  deriving Repr

def ShareUsufruct.scope (f : ShareUsufruct) (time : Tick) (source : String) : Guard := .all [
  f.usufruct.earlierConstitution time source, f.ownership.scope,
  .check "Nießbrauch, gemeinschaftliche Sache und der mit dem Recht belastete Anteil sind konkret zugeordnet"
    (f.usufruct.thing.id == f.ownership.thing.id && f.usufruct.owner == f.coowner && f.ownership.asOf ≤ time),
  f.ownership.shareGuard f.coowner f.share source,
  .fact "Der Nießbrauch besteht an diesem Bruchteil im konkret geprüften Zeitpunkt"
    f.constitutedPreciselyOnShare [source]]

inductive ShareActivity where
  | administer | chooseUse | dealWithShare | other | unknown | disputed
  deriving Repr

def ShareActivity.qualifies : ShareActivity → Evidence
  | .administer | .chooseUse => .yes | .dealWithShare | .other => .no | .unknown => .unknown | .disputed => .disputed

def shareUseRule (f : ShareUsufruct) (activity : ShareActivity) (rightExistsInCommunity : Evidence) : Branch String :=
  let source := shareUseSource
  finding "share-management-or-use" [source] f.share
    s!"{f.usufruct.beneficiary} darf das geprüfte Verwaltungs- oder Benutzungsrecht aus der Miteigentümergemeinschaft ausüben."
    (.all [f.scope f.usufruct.asOf source, f.usufruct.activeAt f.usufruct.asOf source,
      .fact "Das konkrete Recht betrifft Verwaltung der Sache oder Art ihrer Benutzung" activity.qualifies [source],
      .fact "Die bezeichnete Verwaltungs- oder Benutzungsbefugnis besteht aus dieser Miteigentümergemeinschaft"
        rightExistsInCommunity [source]])

structure JointRequest where
  act : Occurrence
  share : String
  eitherForBoth : Evidence := .unknown
  holderParticipatesLegally : Evidence := .unknown
  coownerParticipatesLegally : Evidence := .unknown
  authorityToSeekDissolution : Evidence := .unknown
  deriving Repr

def ShareUsufruct.jointly (f : ShareUsufruct) (a : JointRequest) : Guard := .all [
  .fact "Aufhebungsverlangen ist gemeinschaftlich für Miteigentümer und Nießbraucher formuliert"
    a.eitherForBoth [dissolutionSource],
  .fact s!"{f.usufruct.beneficiary} wirkt rechtlich an dem konkreten Verlangen mit"
    a.holderParticipatesLegally [dissolutionSource],
  .fact s!"{f.coowner} wirkt rechtlich an demselben Verlangen mit" a.coownerParticipatesLegally [dissolutionSource]]

def shareDissolutionRule (f : ShareUsufruct) (a : JointRequest) (joint : Bool) : Branch String :=
  let source := dissolutionSource
  finding (if joint then "joint-share-dissolution" else "one-sided-share-dissolution-barred") [source] f.share
    (if joint then "Miteigentümer und Nießbraucher können im bezeichneten Fall gemeinschaftlich die Aufhebung verlangen."
      else "Das konkret einseitige Aufhebungsverlangen erfüllt die Voraussetzung gemeinschaftlichen Verlangens nicht.")
    (.all [f.scope a.act.atTime source, f.usufruct.activeAt a.act.atTime source,
      observed a.act f.usufruct.asOf "Aufhebungsverlangen aus der Gemeinschaft" [source],
      .check "Verlangen betrifft denselben Anteil" (a.share == f.share),
      if joint then .all [f.jointly a,
        .fact "Die übrigen Voraussetzungen der Aufhebung sind für diese Gemeinschaft festgestellt"
          a.authorityToSeekDissolution [source]] else .deny (f.jointly a)]) (some a.act.atTime)

structure DissolutionSubstitute where
  dissolution : Occurrence
  previousThing : String
  previousShare : String
  substitute : String
  legalDissolutionOfCommunity : Evidence := .unknown
  substitutesThatShare : Evidence := .unknown
  deriving Repr

def shareSubstituteRule (f : ShareUsufruct) (d : DissolutionSubstitute) : Branch String :=
  let source := substituteShareSource
  finding "usufruct-on-share-substitute" [source] d.substitute
    s!"{f.usufruct.beneficiary} erhält den Nießbrauch an dem konkret an die Stelle des Anteils getretenen Gegenstand."
    (.all [f.scope d.dissolution.atTime source,
      observed d.dissolution f.usufruct.asOf "Rechtlich vollzogene Aufhebung der Gemeinschaft" [source],
      .check "Aufhebung und Ersatz betreffen genau die gemeinschaftliche Sache und den belasteten Anteil"
        (d.previousThing == f.ownership.thing.id && d.previousShare == f.share && !d.substitute.isEmpty),
      .fact "Die bezeichnete Gemeinschaft wurde rechtlich wirksam aufgehoben" d.legalDissolutionOfCommunity [source],
      .fact "Gegenstand tritt bei dieser Aufhebung gerade an die Stelle des Anteils"
        d.substitutesThatShare [source]]) (some d.dissolution.atTime)

inductive ConsumptionKind where
  | intendedConsumption | intendedAlienation | merchandiseStock | otherInventory | ordinary | unknown | disputed
  deriving Repr

def ConsumptionKind.qualifies : ConsumptionKind → Evidence
  | .intendedConsumption | .intendedAlienation | .merchandiseStock | .otherInventory => .yes
  | .ordinary => .no | .unknown => .unknown | .disputed => .disputed

structure ConsumableUsufruct where
  usufruct : Usufruct
  grantor : String
  item : String
  consumption : ConsumptionKind
  criteriaUnderSection92 : Evidence := .unknown
  grantorLegallyEstablished : Evidence := .unknown
  deriving Repr

def ConsumableUsufruct.scope (f : ConsumableUsufruct) (source : String) : Guard := .all [
  f.usufruct.earlierConstitution f.usufruct.began.atTime source, f.usufruct.thing.isKind .movable source,
  .check "Verbrauchbare Sache und Besteller sind für diesen Nießbrauch identifiziert"
    (f.item == f.usufruct.thing.id && !f.grantor.isEmpty),
  .fact "Besteller des konkreten Nießbrauchs ist rechtlich festgestellt" f.grantorLegallyEstablished [source],
  .fact "Sache ist nach ihrer Bestimmung oder Zugehörigkeit zur bezeichneten Gruppe verbrauchbar"
    f.consumption.qualifies [source],
  .fact "Die gesetzlichen Kriterien des § 92 sind für gerade diese Sache erfüllt"
    f.criteriaUnderSection92 [source]]

def consumableTitleRule (f : ConsumableUsufruct) : Branch String :=
  finding "title-to-consumable" [consumableTitleSource] f.item
    s!"{f.usufruct.beneficiary} wird mit Bestellung des Nießbrauchs Eigentümer der bezeichneten verbrauchbaren Sache."
    (f.scope consumableTitleSource) (some f.usufruct.began.atTime)

structure AssessedConsumableValue where
  quote : String
  thing : String
  right : String
  valuationAt : Tick
  legallyDeterminedValue : Evidence := .unknown
  deriving Repr

def consumableValueAtEndRule (f : ConsumableUsufruct) (valuation : Option AssessedConsumableValue := none) : Branch String :=
  let source := consumableValueSource
  let assessment := match valuation with
    | none => Guard.top
    | some v => .all [.check "Der bezifferte Anspruch betrifft gerade diese Sache zur Zeit der Bestellung"
         (!v.quote.isEmpty && v.thing == f.item && v.right == f.usufruct.right && v.valuationAt == f.usufruct.began.atTime),
       .fact "Der bezeichnete Wert der Sache zum Bestellungszeitpunkt ist rechtlich festgestellt"
         v.legallyDeterminedValue [source]]
  finding (if valuation.isSome then "establishment-value-identified-at-end" else "value-payable-at-end") [source] f.item
    s!"{f.usufruct.beneficiary} hat dem Besteller {f.grantor} nach Beendigung den Wert im Zeitpunkt der Bestellung zu ersetzen."
    (.all [f.scope source, assessment,
      f.usufruct.ends.guard "Wirksame Beendigung des Nießbrauchs an der verbrauchbaren Sache" [source]
        (fun e => e.matchesUsufruct f.usufruct f.usufruct.asOf source)])
    (f.usufruct.ends.selected.map (·.occurrence.atTime))

structure ExpertValueRequest where
  requester : String
  matter : String
  competentExpert : Evidence := .unknown
  deriving Repr

def expertValueRule (f : ConsumableUsufruct) (x : ExpertValueRequest) : Branch String :=
  let source := expertValueSource
  finding "expert-assessment-of-value" [source] f.item
    s!"{x.requester} kann den maßgeblichen Wert auf eigene Kosten durch Sachverständige feststellen lassen."
    (.all [f.scope source,
      .check "Verlangen ist bezeichnet und stammt vom Besteller oder vom Nießbraucher"
        (!x.matter.isEmpty && (x.requester == f.grantor || x.requester == f.usufruct.beneficiary)),
      .fact "Konkrete sachverständige Wertermittlung ist für diesen Wert geeignet" x.competentExpert [source]])

def consumableSecurityRule (f : ConsumableUsufruct) (valueClaimAtRisk : Evidence) : Branch String :=
  finding "security-for-consumable-value" [securitySource] f.item
    s!"Der Besteller {f.grantor} kann für den konkret gefährdeten Wertersatzanspruch Sicherheitsleistung verlangen."
    (.all [f.scope securitySource,
      .fact "Gefährdung betrifft den konkreten Anspruch des Bestellers auf Ersatz des ursprünglichen Wertes"
        valueClaimAtRisk [securitySource]])

private def event (name : String) (time : Tick) : Occurrence := ⟨name, time, .yes⟩
private def closed (item : α) : Record α := ⟨some item, .yes⟩
private def absent : Record α := { closed := .yes }
private def unresolved (b : Branch String) : Bool := !b.supported && !(b.guard.established false)

private def plot : Possession.Thing := ⟨"Grundstück R", .land⟩
private def movable : Possession.Thing := ⟨"bewegliche Sache S", .movable⟩
private def corporate : Usufruct := ⟨"Nießbrauch R", plot, "O", "Alt-GmbH", 60,
  event "Recht begründet" 4, .yes, absent⟩
private def natural : Usufruct := { corporate with beneficiary := "A" }
private def naturalMovable : Usufruct := { natural with right := "Nießbrauch S", thing := movable }
private def claim : GrantClaim := ⟨"Einräumungsanspruch C", plot, "O", corporate.beneficiary,
  event "Anspruch begründet" 6, 60, .yes⟩
private def successionAct := event "Gesamtrechtsnachfolge wird wirksam" 25
private def succession : UniversalSuccession := ⟨successionAct, corporate.beneficiary, "N", .yes, .yes, .no⟩
private def successionTransfer : Transition := ⟨.right corporate, .juridicalPerson, "N", successionAct,
  .universal succession, .yes⟩
private def naturalTransfer : Transition := {
  successionTransfer with
  interest := .right natural
  holderKind := .naturalPerson
  mechanism := .other
}
private def successionClaim : Transition := { successionTransfer with interest := .claim claim }

private def businessEvent := event "Unternehmensteil und Recht übertragen" 26
private def designation : AuthorityDesignation := .byJusticeAdministration "Verordnung L 1" "Verordnung L 2" .yes .yes
private def declared : AuthorityDetermination := ⟨event "Erklärung der zuständigen Stelle" 22,
  "Land L", "Landesbehörde L", businessEvent.name, "Betrieb B", corporate.right, corporate.beneficiary, "N",
  designation, .yes, .yes⟩
private def business : BusinessSuccession := ⟨"Betrieb B", businessEvent.name, .part, "Land L", .yes, .yes,
  closed declared, .yes⟩
private def businessTransfer : Transition := ⟨.right corporate, .juridicalPerson, "N", businessEvent, .business business, .yes⟩
private def unsuitableBusiness : Transition := { businessTransfer with
  mechanism := .business { business with order := closed { declared with suitabilityEstablished := .no } } }
private def laterAuthorityBusiness : Transition := { businessTransfer with
  mechanism := .business { business with order := closed { declared with pronounced := event "Erklärung erst später" 27 } } }
private def rightEndedAfterTransfer : Transition := { businessTransfer with
  interest := .right { corporate with ends := closed ⟨event "Übertragenes Recht endet später" 38, corporate.right, plot.id, .yes⟩ } }

private def delegated : ExerciseDelegation := ⟨natural, "D", event "Ausübung D überlassen" 20, .yes⟩
private def proposedCharge : SpecialTransferBurden := ⟨.right corporate, .juridicalPerson, .attachment, .yes⟩
private def ownerRelation : ExistingOwnerRelation := ⟨"Unterhaltung Pflicht R", corporate.right,
  corporate.owner, corporate.beneficiary, .yes, .yes⟩
private def ownerAgreement : AgreementAboutOwnerRelation := ⟨ownerRelation, event "Vereinbarung zu Unterhaltung" 18, .yes, .yes⟩
private def ownerCompensation : TransferCompensation := ⟨corporate.owner, .owner, .yes⟩
private def tenancy : TenantRelation := ⟨"Pachtvertrag R", plot.id, corporate.beneficiary, "Mieter P",
  event "Vertrag abgeschlossen" 15, .lease, .yes⟩
private def rival : ConcurrentUseRights := ⟨natural, "Nutzungsrecht B", plot.id, "B", .yes, .yes,
  .partiallyIncompatible, "Hofzugang R", "B", "Belegte Nutzungsregelung", .yes⟩

private def dies : HolderCeasing := ⟨natural, .naturalPerson, "A", event "Tod A" 32, .yes, absent⟩
private def liquidated : HolderCeasing := ⟨corporate, .juridicalPerson, corporate.beneficiary,
  event "Rechtsträger endet" 36, .yes, absent⟩
private def continues : HolderCeasing := { liquidated with event := successionAct, continuingTransfer := closed successionTransfer }
private def sameInstantDifferentEvent : HolderCeasing := { liquidated with
  event := event "rechtlich anderer Vorgang" 25, continuingTransfer := closed successionTransfer }

private def releaseMatter : LandRegisterTransactions.Matter := ⟨"Aufhebung R", plot.id,
  natural.beneficiary, natural.owner, "Amt G", .yes, 60⟩
private def releaseAct : LandRegisterTransactions.ReleaseDeclaration := ⟨event "Aufgabeerklärung" 23,
  releaseMatter.id, natural.right, natural.beneficiary, .beneficiary natural.owner, .yes, .yes⟩
private def deletion : LandRegisterTransactions.RegisterRecord := ⟨event "Löschung Nießbrauch R" 28,
  releaseMatter.id, releaseMatter.registry, .deletion, .yes⟩
private def landRelease : LandRegisterTransactions.ReleaseFacts := ⟨releaseMatter, natural.right,
  closed releaseAct, closed deletion, absent, .no, .yes⟩
private def releasesAccessory : AccessoryRelease := ⟨natural, landRelease, naturalMovable, .yes, .doubtAfterInterpretation, .yes⟩
private def consolidates : Consolidation := ⟨naturalMovable, event "A erwirbt Eigentum an S" 34,
  "A", .yes, "bezeichneter Umfang an S", .no⟩
private def waives : MovableWaiver := ⟨naturalMovable, event "Aufgabeempfang S" 30, "O", "Besteller B", .yes, .yes, .yes, .yes⟩
private def waiverAfterEnd : MovableWaiver := { waives with
  usufruct := { naturalMovable with ends := closed ⟨event "Anderes früheres Ende" 29, naturalMovable.right, movable.id, .yes⟩ } }
private def sameWaiverEnd : MovableWaiver := { waives with
  usufruct := { naturalMovable with ends := closed ⟨waives.declaration, naturalMovable.right, movable.id, .yes⟩ } }
private def simultaneousUnrelatedEnd : MovableWaiver := { waives with
  usufruct := { naturalMovable with ends := closed ⟨event "Andere zeitgleiche Beendigung" 30, naturalMovable.right, movable.id, .yes⟩ } }

private def interference : OwnershipProtectionAndCoownership.Interference := ⟨"Einwirkung S", ⟨movable, "A", .no⟩,
  "D", "abgrenzbarer Abschnitt", 60, .otherInterference, .yes, .yes, .further .yes, [], .yes⟩
private def affects : InterferenceWithUse := ⟨naturalMovable, interference, .yes⟩
private def useTolerance : OwnershipProtectionAndCoownership.Tolerance := ⟨interference.id, movable.id, "A", "D", interference.part,
  .only .remove, 30, .through 61, .evaluated "konkrete Duldungsgrundlage A/D" .yes⟩
private def recovery : UsePossessionRecovery := ⟨naturalMovable, "D", movable.id, .yes, .yes, .no, .yes⟩

private def fractional : OwnershipProtectionAndCoownership.FractionalOwnership := ⟨plot,
  [⟨"Anteil 1", natural.owner, .yes⟩, ⟨"Anteil 2", "B", .yes⟩], 20, .yes, .yes⟩
private def share : ShareUsufruct := ⟨natural, fractional, "Anteil 1", natural.owner, .yes⟩
private def jointRequest : JointRequest := ⟨event "Aufhebung gemeinsam beantragt" 40, share.share, .yes, .yes, .yes, .yes⟩
private def substitute : DissolutionSubstitute := ⟨event "Gemeinschaft aufgehoben" 50, plot.id, share.share,
  "Anteilssurrogat T", .yes, .yes⟩

private def stock : Possession.Thing := ⟨"Verbrauchssache W", .movable⟩
private def consumable : ConsumableUsufruct := ⟨{ natural with right := "Nießbrauch W", thing := stock },
  "Besteller C", stock.id, .merchandiseStock, .yes, .yes⟩
private def endedConsumable : ConsumableUsufruct := { consumable with usufruct := { consumable.usufruct with
  ends := closed ⟨event "Recht endet" 55, consumable.usufruct.right, stock.id, .yes⟩ } }
private def recordedValue : AssessedConsumableValue := ⟨"Wertgutachten W", stock.id, consumable.usufruct.right,
  consumable.usufruct.began.atTime, .yes⟩
private def expert : ExpertValueRequest := ⟨"Besteller C", "Wertermittlung W", .yes⟩

theorem transferAndUseCases :
    (rightIntransferabilityRule naturalTransfer).supported = true ∧
    (exerciseDelegationRule delegated).supported = true ∧
    (exerciseDelegationRule { delegated with onlyExercise := .no }).guard.established false = true ∧
    (corporateTransferScopeRule successionTransfer.interest .juridicalPerson).supported = true ∧
    (universalTransitionRule successionTransfer false).eventAt = some 25 ∧
    (universalTransitionRule { successionTransfer with mechanism := .universal { succession with expresslyExcluded := .yes } }
      true).eventAt = some 25 ∧
    unresolved (universalTransitionRule { successionTransfer with mechanism := .universal { succession with expresslyExcluded := .unknown } }
      false) = true ∧
    (partnershipRule successionTransfer.interest .legallyCapablePartnership).supported = true ∧
    (grantClaimRule successionClaim.interest .juridicalPerson).supported = true ∧
    (universalTransitionRule successionClaim false).supported = true := by decide

theorem stateDeterminationCases :
    (businessTransitionRule businessTransfer).eventAt = some 26 ∧
    (authorityBindingRule businessTransfer).supported = true ∧
    (authorityDesignationRule businessTransfer false).supported = true ∧
    (authorityDesignationRule businessTransfer true).supported = true ∧
    (authorityFindingRule unsuitableBusiness false).supported = true ∧
    (authorityBindingRule unsuitableBusiness).supported = true ∧
    (businessTransitionRule unsuitableBusiness).guard.established false = true ∧
    (authorityFindingRule laterAuthorityBusiness true).supported = true ∧
    (businessTransitionRule rightEndedAfterTransfer).eventAt = some 26 ∧
    unresolved (businessTransitionRule laterAuthorityBusiness) = true := by decide

theorem takeoverEffectsCases :
    (protectedFromEncumbranceRule proposedCharge).supported = true ∧
    (protectedFromEncumbranceRule { proposedCharge with request := .pledge }).supported = true ∧
    (protectedFromEncumbranceRule { proposedCharge with request := .additionalUsufruct }).supported = true ∧
    (relationEntryRule successionTransfer ownerRelation).eventAt = some 25 ∧
    (relationEntryRule successionTransfer { ownerRelation with counterparty := "Andere Person" }).guard.established false = true ∧
    (successorAgreementRule businessTransfer ownerAgreement).eventAt = some 26 ∧
    (noTransitionCompensationRule successionTransfer ownerCompensation).supported = true ∧
    (noTransitionCompensationRule businessTransfer ⟨"D", .otherInRemHolder "Recht Z" .yes, .yes⟩).supported = true ∧
    (tenancyTransitionRule businessTransfer tenancy).eventAt = some 26 ∧
    (tenancyTransitionRule businessTransfer { tenancy with subject := "Grundstück Q" }).guard.established false = true ∧
    unresolved (tenancyTransitionEffectsRule businessTransfer tenancy) = true := by decide

theorem lifecycleCases :
    (concurrentRightsRule rival).supported = true ∧
    (concurrentRightsRule { rival with equalRank := .no }).guard.established false = true ∧
    (concurrentRightsRule { rival with overlap := .compatible }).guard.established false = true ∧
    (holderCeasingRule dies false).eventAt = some 32 ∧
    (holderCeasingRule liquidated true).eventAt = some 36 ∧
    (holderCeasingRule continues true).guard.established false = true ∧
    (continuationAfterEntityEndRule continues).eventAt = some 25 ∧
    unresolved (holderCeasingRule sameInstantDifferentEvent true) = true ∧
    (accessoryReleaseRule releasesAccessory).eventAt = some 28 ∧
    (accessoryReleaseRule { releasesAccessory with extent := .excludesAccessory }).guard.established false = true ∧
    (accessoryReleaseRule { releasesAccessory with release := { landRelease with deletion := absent } }).guard.established false = true ∧
    (consolidationRule consolidates false).eventAt = some 34 ∧
    (consolidationRule { consolidates with legalInterestInContinuation := .yes } true).eventAt = some 34 ∧
    unresolved (consolidationRule { consolidates with legalInterestInContinuation := .unknown } false) = true ∧
    (movableWaiverRule waives).eventAt = some 30 ∧
    (movableWaiverRule { waives with recipient := "Besteller B" }).eventAt = some 30 ∧
    (movableWaiverRule { waives with recipient := "unbeteiligter Empfang" }).guard.established false = true ∧
    (movableWaiverRule waiverAfterEnd).guard.established false = true ∧
    (movableWaiverRule sameWaiverEnd).eventAt = some 30 ∧
    unresolved (movableWaiverRule simultaneousUnrelatedEnd) = true ∧
    unresolved (movableWaiverRule { waives with recipient := "D", grantor := "" }) = true := by decide

theorem remediesAndFractionalCases :
    (correspondingInterferenceRule affects .remove).supported = true ∧
    (correspondingInterferenceRule { affects with condition := { interference with tolerances := [useTolerance] } } .remove).guard.established false = true ∧
    (correspondingInterferenceRule { affects with condition := { interference with tolerances := [useTolerance] } } .prevent).supported = true ∧
    (correspondingRecoveryRule recovery).supported = true ∧
    (correspondingRecoveryRule { recovery with rightAgainstUsufructuary := .yes }).guard.established false = true ∧
    (shareUseRule share .administer .yes).supported = true ∧
    (shareUseRule share .chooseUse .yes).supported = true ∧
    (shareUseRule share .dealWithShare .yes).guard.established false = true ∧
    (shareDissolutionRule share jointRequest true).eventAt = some 40 ∧
    (shareDissolutionRule share { jointRequest with coownerParticipatesLegally := .no } false).supported = true ∧
    (shareSubstituteRule share substitute).eventAt = some 50 ∧
    (shareSubstituteRule share { substitute with previousShare := "Anteil 2" }).guard.established false = true := by decide

theorem consumableCases :
    (consumableTitleRule consumable).eventAt = some 4 ∧
    (consumableTitleRule { consumable with consumption := .ordinary }).guard.established false = true ∧
    (consumableValueAtEndRule consumable).guard.established false = true ∧
    (consumableValueAtEndRule endedConsumable).eventAt = some 55 ∧
    (consumableValueAtEndRule endedConsumable (some recordedValue)).eventAt = some 55 ∧
    (consumableValueAtEndRule endedConsumable (some { recordedValue with valuationAt := 55 })).guard.established false = true ∧
    (expertValueRule consumable expert).supported = true ∧
    (expertValueRule consumable { expert with requester := "A" }).supported = true ∧
    (consumableSecurityRule consumable .yes).supported = true ∧
    unresolved (consumableSecurityRule consumable .unknown) = true := by decide

private def demo (id description : String) (findings : List (Branch String))
    (asOf : Tick := 60) (issues : List String := []) : PackageCase :=
  ⟨"NT-" ++ id, description, findings, some asOf, [], issues⟩

private def transferExamples : List PackageCase := [
  demo "NICHT-UEBERTRAGBAR" "Die natürliche Person A möchte ihren bestehenden Nießbrauch im gewöhnlichen Übertragungsweg auf N übertragen. Kein §-1059a-Weg ist eröffnet."
    [rightIntransferabilityRule naturalTransfer],
  demo "AUSUEBUNG-UEBERLASSEN" "A überlässt D ausschließlich die Ausübung ihres Nießbrauchs."
    [exerciseDelegationRule delegated, rightIntransferabilityRule naturalTransfer],
  demo "AUSUEBUNG-ODER-RECHT" "Der Vertrag betrifft eine behauptete Übertragung des Rechts selbst. Die Parteivereinbarung betrifft nicht lediglich die Ausübung."
    [exerciseDelegationRule { delegated with onlyExercise := .no }],
  demo "GESAMTRECHTSNACHFOLGE" "Das Vermögen der Alt-GmbH geht im Wege der Gesamtrechtsnachfolge auf N über. Ein ausdrücklicher Ausschluss für dieses Recht liegt nachweislich nicht vor."
    [corporateTransferScopeRule successionTransfer.interest successionTransfer.holderKind,
      universalTransitionRule successionTransfer false, rightIntransferabilityRule successionTransfer],
  demo "GESAMTRECHTSNACHFOLGE-AUSGESCHLOSSEN" "Die Gesamtrechtsnachfolge ist wirksam. Der Übergang gerade dieses Nießbrauchs ist ausdrücklich ausgeschlossen."
    [universalTransitionRule { successionTransfer with mechanism := .universal { succession with expresslyExcluded := .yes } } false,
      universalTransitionRule { successionTransfer with mechanism := .universal { succession with expresslyExcluded := .yes } } true],
  demo "GESAMTRECHTSNACHFOLGE-AUSSCHLUSS-OFFEN" "Die Gesamtrechtsnachfolge ist belegt. Ob der Übergang gerade für den Nießbrauch ausdrücklich ausgeschlossen wurde, bleibt offen."
    [universalTransitionRule { successionTransfer with mechanism := .universal { succession with expresslyExcluded := .unknown } } false],
  demo "RECHTSFAEHIGE-PERSONENGESELLSCHAFT" "Die bisherige Inhaberin ist eine rechtsfähige Personengesellschaft. Ihre sonstigen Vermögenspositionen und der konkrete Nießbrauch gehen durch Gesamtrechtsnachfolge über."
    [partnershipRule successionTransfer.interest .legallyCapablePartnership,
      universalTransitionRule { successionTransfer with holderKind := .legallyCapablePartnership } false],
  demo "ANSPRUCH-EINRAEUMUNG" "Die Alt-GmbH ist Gläubigerin eines wirksamen Anspruchs auf Einräumung. Gegenstand des Übergangs ist dieser Anspruch."
    [grantClaimRule successionClaim.interest successionClaim.holderKind, universalTransitionRule successionClaim false]]

private def businessDemo (id description : String) (f : Transition) : PackageCase :=
  demo id description [businessTransitionRule f, authorityFindingRule f true, authorityFindingRule f false,
    authorityBindingRule f, authorityDesignationRule f false, authorityDesignationRule f true] f.interest.asOf
    ["Der Unternehmensübergang und die Übertragung gerade des Nießbrauchs sind getrennte Tatsachen. Feststellung, Zuständigkeit und konkrete zeitliche Wirksamkeit der Landesbehördenerklärung werden gesondert beurteilt."]

private def businessExamples : List PackageCase := [
  businessDemo "UNTERNEHMENSTEIL" "Die Alt-GmbH überträgt den bezeichneten Betriebsteil. Vor der Übertragung des geeigneten Nießbrauchs wird die Eignung von der wirksam bestimmten Landesbehörde bejaht."
    businessTransfer,
  businessDemo "UNTERNEHMEN-GANZ" "Die Alt-GmbH überträgt das gesamte Unternehmen. Die Landesregierung selbst hat die zuständige Behörde wirksam durch Rechtsverordnung bestimmt."
    { businessTransfer with mechanism := .business { business with
      extent := .undertaking
      order := closed { declared with designation := .byStateGovernment "Verordnung L 3" .yes } } },
  businessDemo "UNTERNEHMEN-EIGNUNG-VERNEINT" "Die zuständige Landesbehörde hat in einer bindenden Erklärung festgestellt, dass der konkrete Nießbrauch den Unternehmenszwecken nicht zu dienen geeignet ist."
    unsuitableBusiness,
  businessDemo "UNTERNEHMEN-ZUSTAENDIGKEIT-OFFEN" "Die Erklärung wurde abgegeben. Ob die benannte Stelle nach der maßgeblichen Rechtsverordnung zuständig ist, ist unbekannt."
    { businessTransfer with mechanism := .business { business with order := closed { declared with designation := .unknown } } },
  businessDemo "UNTERNEHMEN-ERKLAERUNG-NACH-VOLLZUG" "Die Erklärung zur Eignung ergeht erst nach dem als Vollzug angegebenen Rechtswechsel. Die spätere Zuständigkeitsfeststellung wird unabhängig geprüft."
    laterAuthorityBusiness,
  businessDemo "UNTERNEHMEN-RECHT-SPAETER-ERLOSCHEN" "Der Nießbrauch wurde zu t=26 übertragen und ist bei der Beurteilung zu t=60 bereits erloschen. Geprüft wird die frühere Übertragung."
    rightEndedAfterTransfer,
  businessDemo "UNTERNEHMEN-NIESSBRAUCH-NICHT-UEBERTRAGEN" "Das Unternehmen ist übergegangen. Eine gesonderte Übertragung des konkret bezeichneten Nießbrauchs erfolgte nachweislich nicht."
    { businessTransfer with mechanism := .business { business with interestsParticularEffectiveDisposal := .no } },
  businessDemo "UNTERNEHMEN-FALSCHE-AKTE" "Die Feststellung der Landesbehörde betrifft einen anderen Betriebsteil oder eine andere Übertragungsakte."
    { businessTransfer with mechanism := .business { business with order := closed { declared with businessTransfer := "andere Akte" } } }]

private def transferConsequences : List PackageCase := [
  demo "SONDERREGIME-PFAENDUNG" "Eine Pfändung des Nießbrauchs soll allein auf den Sonderbereich des § 1059a gestützt werden."
    [protectedFromEncumbranceRule proposedCharge],
  demo "SONDERREGIME-VERPFAENDUNG" "Die vorgeschlagene Verpfändung soll auf Grundlage des § 1059a zulässig sein."
    [protectedFromEncumbranceRule { proposedCharge with request := .pledge }],
  demo "SONDERREGIME-WEITERER-NIESSBRAUCH" "Die mögliche Belastung des bestehenden Nießbrauchs mit einem weiteren Nießbrauch wird aus § 1059a hergeleitet."
    [protectedFromEncumbranceRule { proposedCharge with request := .additionalUsufruct }],
  demo "EINTRITT-IN-EIGENTUEMERVERHAELTNIS" "Der neue Berechtigte tritt in der Gesamtrechtsnachfolge die Position in der Unterhaltspflicht gegenüber O an."
    [relationEntryRule successionTransfer ownerRelation],
  demo "EINTRITT-ANDERE-GEGENPARTEI" "Die vorgelegte Unterhaltspflicht betrifft eine andere Gegenpartei als den Eigentümer des belasteten Grundstücks."
    [relationEntryRule successionTransfer { ownerRelation with counterparty := "Andere Person" }],
  demo "VEREINBARUNG-MIT-SPEZIFISCHER-WIRKUNG" "O und die Alt-GmbH haben eine Vereinbarung gerade über die konkret zugeordnete Unterhaltspflicht getroffen. Das Recht wurde mit dem Betriebsteil übertragen."
    [successorAgreementRule businessTransfer ownerAgreement],
  demo "ENTSCHAEDIGUNG-EIGENTUEMER" "O beansprucht Entschädigung allein wegen des Übergangs des konkreten Nießbrauchs."
    [noTransitionCompensationRule successionTransfer ownerCompensation],
  demo "ENTSCHAEDIGUNG-DINGLICH-BERECHTIGTER" "D ist Inhaber eines sonstigen dinglichen Rechts an der Sache und verlangt Entschädigung allein wegen der Übertragung des Nießbrauchs."
    [noTransitionCompensationRule businessTransfer ⟨"D", .otherInRemHolder "Recht Z" .yes, .yes⟩],
  demo "ENTSCHAEDIGUNG-ANDERE-GRUNDLAGE" "Der konkret geprüfte Entschädigungsanspruch beruht nachweislich nicht allein auf der Übertragung. Die Voraussetzungen einer anderen Anspruchsgrundlage bleiben gesondert."
    [noTransitionCompensationRule businessTransfer { ownerCompensation with claimedFromTransitionAlone := .no }],
  demo "UNTERNEHMENSUEBERTRAGUNG-PACHT" "Der vorherige Nießbraucher hat Pacht über die Dauer des Nießbrauchs hinaus vereinbart. Der Nießbrauch wird übertragen, während die Pacht überdauert."
    [tenancyTransitionRule businessTransfer tenancy, tenancyTransitionEffectsRule businessTransfer tenancy],
  demo "UNTERNEHMENSUEBERTRAGUNG-MIETE" "Das konkrete Grundstück wurde vom bisherigen Nießbraucher über die Dauer des Rechts hinaus vermietet."
    [tenancyTransitionRule businessTransfer { tenancy with kind := .tenancy }],
  demo "UNTERNEHMENSUEBERTRAGUNG-FALSCHES-GRUNDSTUECK" "Der Pachtvertrag betrifft ein anderes Grundstück als der übertragene Nießbrauch."
    [tenancyTransitionRule businessTransfer { tenancy with subject := "Grundstück Q" }]]

private def endExamples : List PackageCase := [
  demo "GLEICHRANG-INKOMPATIBLE-NUTZUNG" "Der Nießbrauch und das andere Nutzungsrecht sind gleichrangig, können aber im bezeichneten Umfang nur teilweise nebeneinander ausgeübt werden. B verlangt die angemessene Ausübungsregelung."
    [concurrentRightsRule rival],
  demo "GLEICHRANG-VEREINBARE-NUTZUNG" "Zwei gleichrangige Rechte können im bezeichneten Umfang gemeinsam ausgeübt werden."
    [concurrentRightsRule { rival with overlap := .compatible }],
  demo "UNGLEICHRANG-INKOMPATIBLE-NUTZUNG" "Die gleichzeitige Ausübung ist nicht möglich. Der Rang der beiden Rechte ist ausdrücklich verschieden."
    [concurrentRightsRule { rival with equalRank := .no, overlap := .impossible }],
  demo "GLEICHRANG-OFFEN" "Die Unvereinbarkeit der Nutzung im bezeichneten Umfang ist belegt. Ob die Rechte gleichen Rang haben, ist ungeklärt."
    [concurrentRightsRule { rival with equalRank := .unknown }],
  demo "TOD-NATUERLICHE-PERSON" "A ist die natürliche Person, der der konkret bezeichnete Nießbrauch zusteht, und stirbt zu t=32."
    [holderCeasingRule dies false],
  demo "ENDE-JURISTISCHE-PERSON" "Alt-GmbH endet rechtlich zu t=36. Ein einschlägiger Übergang dieses Rechts ist nachweislich ausgeschlossen."
    [holderCeasingRule liquidated true],
  demo "ENDE-PERSONENGESELLSCHAFT" "Eine rechtsfähige Personengesellschaft erlischt rechtlich und der Nießbrauch wird nicht übertragen."
    [holderCeasingRule { liquidated with kind := .legallyCapablePartnership } true],
  demo "ENDE-MIT-GLEICHZEITIGEM-UEBERGANG" "Genau derselbe wirksame Gesamtrechtsnachfolgevorgang beendet die Alt-GmbH und führt den Nießbrauch bei N fort."
    [holderCeasingRule continues true, continuationAfterEntityEndRule continues],
  demo "ENDE-GLEICHE-ZEITMARKE-OFFEN" "Aufgabe des bisherigen Rechtsträgers und behaupteter Übergang tragen dieselbe Zeitmarke. Ihre rechtliche Zusammengehörigkeit ist ungeklärt."
    [holderCeasingRule sameInstantDifferentEvent true, continuationAfterEntityEndRule sameInstantDifferentEvent],
  demo "AUFHEBUNG-ZUBEHOER-ZWEIFEL" "Die Aufgabeerklärung betrifft den Grundstücksnießbrauch; die Löschung erfolgt zu t=28. Nach Auslegung verbleibt ein Zweifel über das Zubehör."
    [accessoryReleaseRule releasesAccessory],
  demo "AUFHEBUNG-ZUBEHOER-VERTRAGLICH-AUSGESCHLOSSEN" "Die rechtsgeschäftliche Aufhebung erfasst ausdrücklich nur den Grundstücksnießbrauch selbst."
    [accessoryReleaseRule { releasesAccessory with extent := .excludesAccessory }],
  demo "AUFHEBUNG-ZUBEHOER-LOESCHUNG-FEHLT" "Die Aufgabeerklärung liegt vor, eine Löschung desselben Rechts ist nachweislich noch nicht eingetreten."
    [accessoryReleaseRule { releasesAccessory with release := { landRelease with deletion := absent } }],
  demo "ZUSAMMENTREFFEN-BEWEGLICHE-SACHE" "A erwirbt Eigentum an der bereits mit ihrem Nießbrauch belasteten beweglichen Sache. Ein Fortbestandsinteresse ist für den geprüften Umfang ausgeschlossen."
    [consolidationRule consolidates false, consolidationRule consolidates true],
  demo "ZUSAMMENTREFFEN-FORTBESTANDSINTERESSE" "A vereinigt dieselben Rechte in ihrer Person. Für den bezeichneten Umfang liegt jedoch ein rechtlich festgestelltes Interesse am Fortbestand vor."
    [consolidationRule { consolidates with legalInterestInContinuation := .yes } false,
      consolidationRule { consolidates with legalInterestInContinuation := .yes } true],
  demo "ZUSAMMENTREFFEN-INTERESSE-OFFEN" "Ob das rechtliche Interesse am Fortbestand im bezeichneten Umfang gegeben ist, bleibt ungeklärt."
    [consolidationRule { consolidates with legalInterestInContinuation := .unknown } false,
      consolidationRule { consolidates with legalInterestInContinuation := .unknown } true],
  demo "AUFGABE-BEWEGLICHE-SACHE-EIGENTUEMER" "Der Nießbraucher erklärt die Aufgabe der beweglichen Rechtsposition. Die Erklärung geht dem Eigentümer zu."
    [movableWaiverRule waives],
  demo "AUFGABE-BEWEGLICHE-SACHE-BESTELLER" "Die Aufgabeerklärung geht dem ursprünglichen Besteller B zu, der nicht der heutige Eigentümer ist."
    [movableWaiverRule { waives with recipient := "Besteller B", sameOwnerVerified := .no }],
  demo "AUFGABE-BEWEGLICHE-SACHE-FALSCHER-ADRESSAT" "Die Aufgabeerklärung geht einer Person zu, die weder Eigentümer noch Besteller ist."
    [movableWaiverRule { waives with recipient := "unbeteiligter Empfang" }],
  demo "AUFGABE-BEWEGLICHE-SACHE-RECHT-SCHON-ERLOSCHEN" "Das Recht war bereits vor dem rechtlichen Zugang der Aufgabeerklärung erloschen."
    [movableWaiverRule waiverAfterEnd],
  demo "AUFGABE-BEWEGLICHE-SACHE-SELBES-EREIGNIS" "Der als Ende bezeichnete Vorgang ist gerade das Wirksamwerden der Aufgabeerklärung gegenüber dem Eigentümer."
    [movableWaiverRule sameWaiverEnd],
  demo "AUFGABE-BEWEGLICHE-SACHE-GLEICHE-ZEITMARKE-OFFEN" "Die Aufgabe und ein anderer möglicher Erlöschensgrund haben dieselbe Zeitmarke. Ihre rechtliche Reihenfolge ist offen."
    [movableWaiverRule simultaneousUnrelatedEnd],
  demo "AUFGABE-BEWEGLICHE-SACHE-BESTELLER-OFFEN" "D erhält die Aufgabeerklärung und ist nicht der festgestellte Eigentümer. Ob D der ursprüngliche Besteller ist, bleibt offen."
    [movableWaiverRule { waives with recipient := "D", grantor := "" }]]

private def remedyAndShareExamples : List PackageCase := [
  demo "ABWEHR-ENTSPRECHEND-1004" "Die Einwirkung eines Störers beeinträchtigt den konkreten Nießbrauch und dauert an. Weitere Einwirkungen sind zu besorgen. Eine einschlägige Duldungspflicht ist ausgeschlossen."
    [correspondingInterferenceRule affects .remove, correspondingInterferenceRule affects .prevent],
  demo "ABWEHR-DULDUNG-TEILWIRKUNG" "Die Duldung ist auf den konkreten Beseitigungsanspruch begrenzt. Die Voraussetzungen der Unterlassung werden gesondert geprüft."
    [correspondingInterferenceRule { affects with condition := { interference with tolerances := [useTolerance] } } .remove,
      correspondingInterferenceRule { affects with condition := { interference with tolerances := [useTolerance] } } .prevent],
  demo "ABWEHR-ENTSPRECHEND-985" "D besitzt die Sache und beeinträchtigt den Nießbrauch. Ein Recht zum Besitz gegenüber A besteht nachweislich nicht."
    [correspondingRecoveryRule recovery],
  demo "ABWEHR-BESITZRECHT" "D besitzt die Sache, ist aber im Verhältnis zum Nießbraucher zum Besitz berechtigt."
    [correspondingRecoveryRule { recovery with rightAgainstUsufructuary := .yes }],
  demo "ABWEHR-WEITERE-FOLGEN-OFFEN" "Ein beeinträchtigender Besitzvorgang ist belegt. Eine gesonderte entsprechende Ersatzfolge aus dem Eigentum ist noch zuzuordnen."
    [furtherUseRemediesRule naturalMovable .yes "Eigentümer-Besitzer-Verhältnis und konkrete Ersatzfolge"],
  demo "MITEIGENTUM-VERWALTUNG" "Der Nießbrauch ist an Anteil 1 bestellt. Das streitige Recht betrifft seine Verwaltung, ein weiterer Fall die Art der Benutzung der gemeinschaftlichen Sache."
    [shareUseRule share .administer .yes, shareUseRule share .chooseUse .yes],
  demo "MITEIGENTUM-VERFUEGUNG" "Die geprüfte Handlung betrifft eine Verfügung über den Anteil, keine Verwaltung oder Art der Benutzung."
    [shareUseRule share .dealWithShare .yes],
  demo "MITEIGENTUM-GEMEINSAM-AUFHEBEN" "Miteigentümer und Nießbraucher verlangen die Aufhebung der Gemeinschaft wirksam gemeinschaftlich."
    [shareDissolutionRule share jointRequest true],
  demo "MITEIGENTUM-EINSEITIG-AUFHEBEN" "Die Aufhebung wird allein vom Nießbraucher verlangt. Der Miteigentümer wirkt rechtlich nicht mit."
    [shareDissolutionRule share { jointRequest with coownerParticipatesLegally := .no } true,
      shareDissolutionRule share { jointRequest with coownerParticipatesLegally := .no } false],
  demo "MITEIGENTUM-ERSATZGEGENSTAND" "Die Gemeinschaft wird aufgehoben. Genau der dem Anteil 1 zugeordnete Gegenstand T tritt an die Stelle des Anteils."
    [shareSubstituteRule share substitute],
  demo "MITEIGENTUM-FALSCHER-ANTEIL" "Der bezeichnete Ersatzgegenstand wird dem anderen Anteil zugeordnet."
    [shareSubstituteRule share { substitute with previousShare := "Anteil 2" }]]

private def consumableExamples : List PackageCase := [
  demo "VERBRAUCHSSACHE-WARENLAGER" "Die rechtlich verbrauchbare Sache gehört zu einem Warenlager, das auf Veräußerung der einzelnen Sachen ausgerichtet ist."
    [consumableTitleRule consumable],
  demo "VERBRAUCHSSACHE-BESTIMMUNG" "Der bestimmungsmäßige Gebrauch der beweglichen Sache besteht in ihrem Verbrauch. Die Bestellung des Nießbrauchs ist wirksam."
    [consumableTitleRule { consumable with consumption := .intendedConsumption }],
  demo "GEWOEHNLICHE-GEBRAUCHSSACHE" "Die bewegliche Sache ist eine gewöhnliche Gebrauchssache. Die gesetzlichen Voraussetzungen der Verbrauchbarkeit liegen nicht vor."
    [consumableTitleRule { consumable with consumption := .ordinary, criteriaUnderSection92 := .no }],
  demo "VERBRAUCHSSACHE-ERSATZ-NOCH-NICHT-FAELLIG" "Der Nießbrauch an der verbrauchbaren Sache besteht noch fort. Geprüft werden der bereits vollzogene Eigentumserwerb und der Wertersatz bei Ende."
    [consumableTitleRule consumable, consumableValueAtEndRule consumable],
  demo "VERBRAUCHSSACHE-ERSATZ-BEIM-ENDE" "Der Nießbrauch endet zu t=55. Bewertet wird die Sache mit dem nachgewiesenen Wert der Bestellung zu t=4."
    [consumableValueAtEndRule endedConsumable, consumableValueAtEndRule endedConsumable (some recordedValue)],
  demo "VERBRAUCHSSACHE-FALSCHER-WERTSTICHTAG" "Das vorgelegte Gutachten verwendet den Wert bei Beendigung des Rechts statt des für diese Leistung maßgeblichen Wertes bei Bestellung."
    [consumableValueAtEndRule endedConsumable (some { recordedValue with valuationAt := 55 })],
  demo "VERBRAUCHSSACHE-SACHVERSTAENDIGE" "Der Besteller und der Nießbraucher möchten jeweils eine sachverständige Wertermittlung veranlassen."
    [expertValueRule consumable expert, expertValueRule consumable { expert with requester := "A" }],
  demo "VERBRAUCHSSACHE-SICHERHEIT" "Der konkrete Anspruch des Bestellers auf Wertersatz ist gefährdet."
    [consumableSecurityRule consumable .yes],
  demo "VERBRAUCHSSACHE-SICHERHEIT-OFFEN" "Ob der konkrete Wertersatzanspruch gefährdet ist, bleibt offen."
    [consumableSecurityRule consumable .unknown]]

def package : Package := {
  id := "usufruct-transfer-and-special-cases"
  title := "Übergang, Erlöschen und besondere Fälle des Nießbrauchs (§§ 1059–1067 BGB)"
  cases := transferExamples ++ businessExamples ++ transferConsequences ++ endExamples ++ remedyAndShareExamples ++ consumableExamples
}

end GermanLegalLean.BGB.UsufructTransferAndSpecialCases
