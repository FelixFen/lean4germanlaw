import GermanLegalLean.Statutes.BGB.PartnershipManagementExit

namespace GermanLegalLean.BGB.PartnershipExternalRepresentation

open PartnershipFormationAndSeat PartnershipManagementExit
open PaidBusinessManagement (fact gap chronology ordered)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev participationSource := "bgb.719.1.1.outward-existence-on-participation-with-all-members-consent"
abbrev latestEntrySource := "bgb.719.1.1.outward-existence-at-latest-with-society-registration"
abbrev postponementSource := "bgb.719.2.1.agreed-later-external-formation-ineffective-against-third-party"
abbrev jointSource := "bgb.720.1.1.joint-representation-by-all-members-by-default"
abbrev alternativeSource := "bgb.720.1.1.partnership-agreement-may-set-different-representation-structure"
abbrev specificSource := "bgb.720.2.1.joint-representatives-may-authorize-a-member-for-particular-business"
abbrev allScopeSource := "bgb.720.3.1.general-representation-covers-all-company-business"
abbrev noLimitSource := "bgb.720.3.2.scope-limit-ineffective-against-third-parties"
abbrev examplesLimitSource := "bgb.720.3.3.transaction-condition-time-and-place-limits-ineffective"
abbrev deprivationSource := "bgb.720.4.1.representative-authority-may-be-withdrawn-under-section-715-5"
abbrev receiptSource := "bgb.720.5.1.declaration-to-any-authorized-representative-suffices"

structure OutwardHistory where
  ref : Ref
  participation : Datum (Option PublicParticipation)
  registration : RegisterReview
  actualActWasFirstQualifyingParticipation : Evidence := .unknown
  participationHistoryCheckedThrough : Datum Tick := .unknown
  registrationHistoryCheckedThrough : Datum Tick := .unknown
  deriving Repr

private def consentedParticipation (p : PublicParticipation) (c : Company) : Guard :=
  if p.ref != c.formation.ref then gap participationSource "Auftreten im Rechtsverkehr betrifft eine andere Gesellschaft"
  else
    let action := Guard.all [p.authority.matches c.formation p.action.atTime participationSource,
      .check "Konkretes Auftreten im Rechtsverkehr ist eindeutig identifiziert" !p.action.name.isEmpty,
      p.action.observed c.formation.asOf "Die Gesellschaft ist als solche gegenüber einem Dritten im Rechtsverkehr aufgetreten" [participationSource],
      chronology participationSource [c.formation.founded,p.action],
      followsOrSameEvent participationSource "Die konkret gegründete Gesellschaft war beim eigenen tatsächlichen Auftreten bereits gebildet"
        c.formation.founded p.action p.afterFormationAtSharedMarker,
      fact participationSource "Die Gesellschaft hat in dem festgestellten Vorgang tatsächlich nach außen teilgenommen" p.companyActuallyActedInLegalRelations,
      fact participationSource "Alle tatsächlich beteiligten Gesellschafter haben genau diesem Auftreten im Rechtsverkehr zugestimmt"
        p.everyMemberConsentedToThisParticipation]
    if !action.established then action
    else
      let will := c.actualWillAt p.action.atTime true
      let consistent := c.willChronology p.action.atTime
      if !consistent.established then consistent
      else if will.established false then
        fact participationSource "Einstimmig getragener Außenauftritt und zur gleichen Zeit belegter gegenteiliger Gesellschaftswille sind widersprüchlich" .disputed
      else if will.premises.any (fun premise => premise.evidence == .disputed) then will
      else action

def OutwardHistory.participatedBy (h : OutwardHistory) (c : Company) (atTime : Tick) : Guard :=
  if h.ref != c.formation.ref then gap participationSource "Teilnahmegeschichte gehört zu einer anderen konkret bezeichneten Gesellschaft"
  else h.participation.checked "Rechtlich zugeordnete tatsächliche Teilnahme der Gesellschaft mit Zustimmung sämtlicher Mitglieder" [participationSource] fun
    | none => h.participationHistoryCheckedThrough.checked "Vollständig geprüfte Teilnahmegeschichte" [participationSource] fun through =>
      if atTime ≤ through then .bottom else gap participationSource "Mögliche Teilnahme nach dem Ende der bestätigten Akte"
    | some p =>
      if p.action.atTime ≤ atTime then
        let proved := consentedParticipation p c
        if proved.established false then h.participationHistoryCheckedThrough.checked "Vollständig geprüfte übrige Teilnahmegeschichte"
          [participationSource] (fun through => if atTime ≤ through then proved else gap participationSource "Ein unzureichender Einzelvorgang entscheidet weitere mögliche Teilnahme nicht")
        else proved
      else if h.actualActWasFirstQualifyingParticipation == .yes && (consentedParticipation p c).established then
        .deny (fact participationSource "Die erste qualifizierte Teilnahme erfolgte tatsächlich erst nach dem Drittgeschäft" .yes)
      else gap participationSource "Die später belegte Teilnahme klärt mögliche frühere qualifizierte Teilnahme nicht"

/-- § 719 fragt nach dem Eintritt der Außenentstehung. Der heutige Registerstand ist eine andere Prüfungsfrage. -/
def OutwardHistory.registeredBy (h : OutwardHistory) (c : Company) (atTime : Tick) : Guard :=
  if h.ref != c.formation.ref then gap latestEntrySource "Registergeschichte gehört zu einer anderen konkret bezeichneten Gesellschaft"
  else match h.registration with
  | .entered entry =>
    let actual := entry.identified c.formation .society latestEntrySource
    if !actual.established then
      if actual.established false then gap latestEntrySource "Der unpassende einzelne Beleg klärt die frühere wirksame Eintragung nicht"
      else actual
    else if entry.entered.atTime < atTime then actual
    else if entry.entered.atTime == atTime then .all [actual,
      fact latestEntrySource "Die nachgewiesene Eintragung war im geprüften Moment bei gleicher Zeitmarke bereits wirksam" entry.effectiveAtEqualMarker]
    else if entry.noPriorEffectiveEntry == .yes then
      .deny (fact latestEntrySource "Die erste wirksame Eintragung ist nach dem geprüften Zeitpunkt erfolgt" .yes)
    else if entry.noPriorEffectiveEntry == .disputed then fact latestEntrySource "Eine frühere Eintragung ist streitig" .disputed
    else gap latestEntrySource "Der späteren Eintragung kann eine noch ungeklärte frühere Eintragung vorausgegangen sein"
  | .notEntered ref reg verifiedAt checked =>
    if ref != h.ref || reg != .society || verifiedAt != atTime then
      gap latestEntrySource "Fehlender Eintrag betrifft nicht genau diese Gesellschaft, Registerart und Zeit"
    else if checked == .yes then
      h.registrationHistoryCheckedThrough.checked "Vollständig geprüfte bisherige Registergeschichte" [latestEntrySource] fun through =>
        if atTime ≤ through then
          .deny (fact latestEntrySource "Die konkrete vollständige Registergeschichte schließt eine jemals zuvor wirksame Eintragung aus" .yes)
        else gap latestEntrySource "Der gegenwärtig fehlende Eintrag klärt eine mögliche frühere Eintragung noch nicht"
    else if checked == .disputed then fact latestEntrySource "Die geprüfte Registerlage ist streitig" .disputed
    else gap latestEntrySource "Eine tatsächlich wirksame frühere Eintragung ist noch nicht geklärt"
  | .unknown => gap latestEntrySource "Rechtlich wirksame Eintragung bis zum maßgeblichen Zeitpunkt"
  | .disputed => fact latestEntrySource "Historische wirksame Registereintragung ist streitig" .disputed

def OutwardHistory.concreteEvents (h : OutwardHistory) (c : Company) : List Occurrence :=
  let participation := match h.participation with
    | .found (some a) => if a.ref == c.formation.ref then [a.action] else []
    | _ => []
  let register := match h.registration with
    | .entered a => if a.ref == c.formation.ref && a.register == .society then [a.entered] else []
    | _ => []
  c.formation.founded :: (participation ++ register)

def OutwardHistory.existsBy (h : OutwardHistory) (c : Company) (atTime : Tick) : Guard :=
  let coherent := chronology participationSource (h.concreteEvents c)
  if !coherent.established then coherent
  else .all [c.formation.existsAt atTime,.any [h.participatedBy c atTime,h.registeredBy c atTime]]

private def withFirstOrKnownAbsent (a : Datum (Option Tick)) (through : Datum Tick) (atTime : Tick) (source : String)
    (answer : Option Tick → Guard) : Guard :=
  a.checked "Erstes nachweislich rechtlich qualifiziertes Ereignis oder vollständig geprüfte Abwesenheit" [source] fun
    | some occurs => answer (if occurs ≤ atTime then some occurs else none)
    | none => through.checked "Bis zum Prüfzeitpunkt vollständige Abwesenheit dieses Gründungsereignisses" [source] fun completed =>
      if atTime ≤ completed then answer none else gap source "Ungeklärter Teil des Zeitraums bis zum gewählten Prüfzeitpunkt"

def OutwardHistory.withFirstExternalMoment (h : OutwardHistory) (c : Company) (atTime : Tick) (next : Tick → Guard) : Guard := .all [
  h.existsBy c atTime,
  let actual : Datum (Option Tick) := match h.participation with
    | .found none => .found none
    | .found (some p) =>
      if h.actualActWasFirstQualifyingParticipation == .yes && (consentedParticipation p c).established then .found (some p.action.atTime)
      else if h.actualActWasFirstQualifyingParticipation == .disputed then .disputed else .unknown
    | .unknown => .unknown
    | .disputed => .disputed
  let entered : Datum (Option Tick) := match h.registration with
    | .entered entry =>
      if entry.noPriorEffectiveEntry == .yes && (entry.identified c.formation .society latestEntrySource).established then .found (some entry.entered.atTime)
      else if entry.noPriorEffectiveEntry == .disputed then .disputed else .unknown
    | .notEntered ref reg verifiedAt known =>
      if ref == h.ref && reg == .society && verifiedAt == atTime && known == .yes then .found none
      else if known == .disputed then .disputed else .unknown
    | .unknown => .unknown
    | .disputed => .disputed
  withFirstOrKnownAbsent actual h.participationHistoryCheckedThrough atTime participationSource fun performed =>
    withFirstOrKnownAbsent entered h.registrationHistoryCheckedThrough atTime latestEntrySource fun registered =>
      match performed,registered with
      | some first,some latest => next (min first latest)
      | some event,none | none,some event => next event
      | none,none => .bottom]

structure LaterFormationClause where
  ref : Ref
  agreement : Occurrence
  forThirdAct : Occurrence
  thirdParty : String
  intendedLaterExternalBeginning : Datum Tick
  invokesContractualDelayAgainstThisThirdParty : Evidence := .unknown
  operativeByActAtSharedMarker : Evidence := .unknown
  deriving Repr

def LaterFormationClause.ineffectiveAgainstThird (a : LaterFormationClause) (c : Company) (h : OutwardHistory) : Guard := .all [
  h.existsBy c a.forThirdAct.atTime,
  .check "Abrede und betroffene Rechtshandlung einer konkreten dritten Person gehören zur bezeichneten Gesellschaft"
    (a.ref == c.formation.ref && !a.agreement.name.isEmpty && !a.forThirdAct.name.isEmpty && !a.thirdParty.isEmpty &&
      a.thirdParty != a.ref.company),
  a.agreement.observed c.formation.asOf "Abrede über ein späteres Entstehen im Außenverhältnis wurde tatsächlich getroffen" [postponementSource],
  a.forThirdAct.observed c.formation.asOf "Die konkret betroffene dritte Person handelt zu dem festgestellten Zeitpunkt" [postponementSource],
  chronology postponementSource (a.agreement :: a.forThirdAct :: h.concreteEvents c),
  followsOrSameEvent postponementSource "Behauptete spätere Entstehung ist für das konkrete Drittgeschäft bereits vereinbart worden"
    a.agreement a.forThirdAct a.operativeByActAtSharedMarker,
  a.intendedLaterExternalBeginning.checked "Vereinbarter späterer Zeitpunkt für äußere Entstehung" [postponementSource] fun delayed =>
    .check "Drittgeschäft liegt vor dem behaupteten späteren, aber nach oder bei dem gesetzlich getragenen Entstehungszeitpunkt"
      (a.forThirdAct.atTime < delayed),
  fact postponementSource "Die bezeichnete Abrede soll die schon rechtlich entstandene Gesellschaft gerade gegenüber dieser dritten Person ausschließen"
    a.invokesContractualDelayAgainstThisThirdParty]

structure RepresentationDefault where
  ref : Ref
  atTime : Tick
  checkedNoDifferentConstitution : Evidence := .unknown
  deriving Repr

structure RepresentationAgreement where
  ref : Ref
  determined : Occurrence
  sufficientGroups : List (List String)
  appliesAsOwnOrganicAuthorityAtExaminedTime : Evidence := .unknown
  afterFormationAtSharedMarker : Evidence := .unknown
  appliesAtSameMarkerAlready : Evidence := .unknown
  earlierTermsAdoptedInThePartnershipContract : Evidence := .unknown
  deriving Repr

inductive RepresentationRule where
  | statutoryJoint (data : RepresentationDefault)
  | agreed (data : RepresentationAgreement)
  | unknown | disputed
  deriving Repr

structure RepresentationAt where
  members : Members
  reviewedAt : Tick
  sourceOfAuthority : RepresentationRule
  earlierRestrictionsOfAuthorityAlreadyAccountedFor : Evidence := .unknown
  deriving Repr

def RepresentationAt.withGroups (r : RepresentationAt) (c : Company) (h : OutwardHistory) (source : String) (answer : List (List String) → Guard) : Guard := .all [
  .any [c.canHoldRightsAndDebts r.reviewedAt,h.existsBy c r.reviewedAt],r.members.matches c.formation r.reviewedAt source,
  fact source "Alle für diesen Zeitpunkt rechtlich maßgeblichen Entziehungen oder Veränderungen der Organzuständigkeit sind bereits geprüft"
    r.earlierRestrictionsOfAuthorityAlreadyAccountedFor,
  match r.sourceOfAuthority with
  | .statutoryJoint baseline =>
    if baseline.ref != c.formation.ref || baseline.atTime != r.reviewedAt then gap jointSource "Vertragsprüfung betrifft eine andere Gesellschaft oder einen anderen Zeitpunkt"
    else .all [fact jointSource "Für diese Gesellschaft und diesen Zeitpunkt ist keine abweichende vertragliche Vertretungsordnung festzustellen"
      baseline.checkedNoDifferentConstitution,answer [r.members.people]]
  | .agreed terms =>
    if terms.ref != c.formation.ref then gap alternativeSource "Vorgelegte Vertretungsabrede gehört zu einer anderen Gesellschaft"
    else .all [
      .check "Alle erfassten Vertretungsgruppen bestehen aus konkret passenden verschiedenen Gesellschaftern"
        (!terms.determined.name.isEmpty && !terms.sufficientGroups.isEmpty && terms.sufficientGroups.all (fun group =>
          !group.isEmpty && distinctPeople group && group.all (fun who => r.members.people.contains who))),
      terms.determined.observed r.reviewedAt "Die konkrete vertragliche Vertretungsordnung ist tatsächlich bestimmt" [alternativeSource],
      chronology alternativeSource [c.formation.founded,terms.determined],
      (if terms.determined.atTime < c.formation.founded.atTime then
        fact alternativeSource "Vorher vereinbarte Vertretungsordnung wurde in diesen Gesellschaftsvertrag übernommen" terms.earlierTermsAdoptedInThePartnershipContract
      else followsOrSameEvent alternativeSource "Die konkrete Vertretungsabrede gehört zum wirksam geschlossenen Gesellschaftsvertrag"
        c.formation.founded terms.determined terms.afterFormationAtSharedMarker),
      (if terms.determined.atTime == r.reviewedAt && terms.determined.name != c.formation.founded.name then
        fact alternativeSource "Abweichende Vertretungsabrede wirkt im bewerteten Moment bereits" terms.appliesAtSameMarkerAlready else .top),
      fact alternativeSource "Angaben beschreiben die wirklich geltende organschaftliche Vertretungsordnung" terms.appliesAsOwnOrganicAuthorityAtExaminedTime,
      answer terms.sufficientGroups]
  | .unknown => gap source "Gesetzliche oder wirksam abweichende organschaftliche Vertretungsordnung"
  | .disputed => fact source "Organschaftliche Vertretungszuständigkeit ist im konkreten Moment streitig" .disputed]

def RepresentationAt.authorityEvents (r : RepresentationAt) (c : Company) : List Occurrence :=
  match r.sourceOfAuthority with
  | .agreed data => if data.ref == c.formation.ref && data.appliesAsOwnOrganicAuthorityAtExaminedTime == .yes then [data.determined] else []
  | _ => []

def RepresentationAt.organCanActBy (r : RepresentationAt) (c : Company) (h : OutwardHistory) (claimedActors : List String) (source : String) : Guard :=
  r.withGroups c h source (fun accepted => .check "Für genau den vorgeschriebenen Vertretungskreis sind die tatsächlich Handelnden festgestellt"
    (distinctPeople claimedActors && accepted.any (fun group =>
      claimedActors.length == group.length && group.all (fun member => claimedActors.contains member))))

structure RepresentationTransaction where
  ref : Ref
  action : String
  group : Datum String
  thirdParty : String
  taken : Occurrence
  performers : List String
  actualCompanyBusiness : Evidence := .unknown
  representedAsActOfSociety : Evidence := .unknown
  provedActorsActuallyPerformedTogether : Evidence := .unknown
  deriving Repr

def RepresentationTransaction.bound (t : RepresentationTransaction) (c : Company) (h : OutwardHistory) (source : String) : Guard := .all [
  h.existsBy c t.taken.atTime,
  .check "Drittgeschäft, handelnde Personen und benannte rechtsfähige Gesellschaft sind eindeutig zugeordnet"
    (t.ref == c.formation.ref && !t.action.isEmpty && !t.taken.name.isEmpty && !t.thirdParty.isEmpty && t.thirdParty != t.ref.company &&
      !t.performers.isEmpty && distinctPeople t.performers),
  t.taken.observed c.formation.asOf "Das betreffende Geschäft wurde tatsächlich im Namen der bezeichneten Gesellschaft vorgenommen" [source],
  chronology source (t.taken :: h.concreteEvents c),
  fact source "Konkrete Rechtshandlung betrifft tatsächlich ein Geschäft der Gesellschaft" t.actualCompanyBusiness,
  fact source "Die konkret Handelnden sind bei diesem Vorgang tatsächlich als Vertreter der Gesellschaft aufgetreten"
    t.representedAsActOfSociety,
  fact source "Tatsächlich mitwirkende Personen sind vollständig benannt und haben das konkrete Geschäft als bezeichnet vorgenommen"
    t.provedActorsActuallyPerformedTogether]

def RepresentationTransaction.organAuthority (t : RepresentationTransaction) (c : Company) (h : OutwardHistory) (r : RepresentationAt) : Guard :=
  let dates := chronology allScopeSource (t.taken :: (h.concreteEvents c ++ r.authorityEvents c))
  if !dates.established then dates else .all [t.bound c h allScopeSource,
  .check "Vertretungsordnung ist für den Zeitpunkt des konkret vorgenommenen Geschäfts festgestellt" (r.reviewedAt == t.taken.atTime),
  r.organCanActBy c h t.performers allScopeSource]

inductive SpecificScope where | exactBusiness (id : String) | businessType (kind : String)
  deriving Repr

def SpecificScope.matches (s : SpecificScope) (t : RepresentationTransaction) : Guard :=
  match s with
  | .exactBusiness id => .check "Ermächtigung bezeichnet genau dieses Geschäft" (!id.isEmpty && id == t.action)
  | .businessType kind => t.group.checked "Rechtlich bestimmte Art des konkret vorgenommenen Geschäfts" [specificSource] fun group =>
    .check "Konkret vorgenommene Rechtshandlung fällt in die ausdrücklich erfasste Geschäftsart" (!kind.isEmpty && group == kind)

structure SpecialAuthorization where
  ref : Ref
  beneficiary : String
  granted : Occurrence
  byRepresentatives : List String
  grantingAuthority : RepresentationAt
  scope : SpecificScope
  expresslyGrantedAndStillActive : Evidence := .unknown
  afterGrantAtSharedMarker : Evidence := .unknown
  deriving Repr

def SpecialAuthorization.allows (a : SpecialAuthorization) (t : RepresentationTransaction) (c : Company) (h : OutwardHistory) (current : Members) : Guard := .all [
  t.bound c h specificSource,current.matches c.formation t.taken.atTime specificSource,
  .check "Ermächtigung und tatsächlich allein handelnder Gesellschafter sind der konkreten Gesellschaft zugeordnet"
    (a.ref == t.ref && t.performers == [a.beneficiary] && current.people.contains a.beneficiary && !a.granted.name.isEmpty &&
      a.grantingAuthority.reviewedAt == a.granted.atTime && a.byRepresentatives.contains a.beneficiary && 2 ≤ a.byRepresentatives.length),
  a.grantingAuthority.organCanActBy c h a.byRepresentatives specificSource,
  a.granted.observed c.formation.asOf "Ermächtigung ist durch die zur Gesamtvertretung befugten Gesellschafter tatsächlich erteilt" [specificSource],
  chronology specificSource (a.granted :: t.taken :: (h.concreteEvents c ++ a.grantingAuthority.authorityEvents c)),
  ordered specificSource "Die Ermächtigung wirkte bereits, als der ermächtigte Gesellschafter das konkrete Geschäft vorgenommen hat"
    a.granted t.taken a.afterGrantAtSharedMarker,
  fact specificSource "Die für dieses bestimmte Geschäft oder diese Geschäftsart konkret erteilte Ermächtigung galt noch"
    a.expresslyGrantedAndStillActive,
  a.scope.matches t]

inductive LimitKind where | deal | kindOfDeal | condition | time | place | otherScope
  deriving BEq, Repr

structure ScopeLimit where
  ref : Ref
  thisBusiness : String
  agreed : Occurrence
  kind : LimitKind
  restrictsExtentOfOtherwiseValidOrgansRepresentation : Evidence := .unknown
  alreadyOperativeAtSharedMarker : Evidence := .unknown
  deriving Repr

def ScopeLimit.cannotInvokeAgainstThird (l : ScopeLimit) (t : RepresentationTransaction) (c : Company) (h : OutwardHistory)
    (r : RepresentationAt) : Guard := .all [
  t.organAuthority c h r,
  .check "Beschränkung betrifft die Reichweite der bestehenden Organvertretungsmacht in genau diesem Drittgeschäft"
    (l.ref == t.ref && l.thisBusiness == t.action && !l.agreed.name.isEmpty),
  l.agreed.observed c.formation.asOf "Behauptete Beschränkung des Vertretungsumfangs ist tatsächlich vereinbart" [noLimitSource],
  chronology noLimitSource (l.agreed :: t.taken :: (h.concreteEvents c ++ r.authorityEvents c)),
  followsOrSameEvent noLimitSource "Die konkret gegen den Dritten angeführte Umfangsbeschränkung war bei diesem Geschäft bereits getroffen"
    l.agreed t.taken l.alreadyOperativeAtSharedMarker,
  fact noLimitSource "Es geht um eine bloße inhaltliche Beschränkung der wirksam bestehenden organschaftlichen Vertretung"
    l.restrictsExtentOfOtherwiseValidOrgansRepresentation]

def ScopeLimit.namedExampleInvalid (l : ScopeLimit) (t : RepresentationTransaction) (c : Company) (h : OutwardHistory)
    (r : RepresentationAt) : Guard := .all [l.cannotInvokeAgainstThird t c h r,
  .check "Beschränkung betrifft Geschäft, Geschäftsart, Umstände, Zeit oder Ort" (l.kind != .otherScope),
  fact examplesLimitSource "Die konkret bezeichnete gesetzlich genannte Umfangsbeschränkung wirkt nicht gegenüber dem Dritten" .yes]

def representationWithdrawn (d : Deprivation) (c : Company) : Guard := d.effect c .externalRepresentation deprivationSource

structure AddressedDeclaration where
  ref : Ref
  declaration : String
  addressedTo : String
  given : Occurrence
  legallyIntendedForSociety : Evidence := .unknown
  otherwiseValidAndEffectiveReceipt : Evidence := .unknown
  deriving Repr

def AddressedDeclaration.suffices (a : AddressedDeclaration) (c : Company) (h : OutwardHistory) (r : RepresentationAt) : Guard :=
  let dates := chronology receiptSource (a.given :: (h.concreteEvents c ++ r.authorityEvents c))
  if !dates.established then dates else .all [h.existsBy c a.given.atTime,
  .check "Abgabe und vorgesehener Empfänger sind genau dieser Gesellschaft und dem Zeitpunkt der Vertretungsprüfung zugeordnet"
    (a.ref == c.formation.ref && !a.declaration.isEmpty && !a.given.name.isEmpty && !a.addressedTo.isEmpty && r.reviewedAt == a.given.atTime),
  a.given.observed c.formation.asOf "Erklärung wurde gegenüber dem bezeichneten Gesellschafter tatsächlich abgegeben" [receiptSource],
  r.withGroups c h receiptSource (fun groups => .check "Der einzelne Empfänger gehört der tatsächlichen organschaftlichen Vertretung an"
    (groups.any (fun group => group.contains a.addressedTo))),
  fact receiptSource "Die konkret abgegebene Erklärung ist für die bezeichnete Gesellschaft bestimmt" a.legallyIntendedForSociety]

def AddressedDeclaration.effectiveGivenOtherRequirements (a : AddressedDeclaration) (c : Company) (h : OutwardHistory) (r : RepresentationAt) : Guard := .all [
  a.suffices c h r,
  fact receiptSource "Der sonstige rechtlich wirksame Zugang und weitere Anforderungen der Erklärung sind getrennt geprüft"
    a.otherwiseValidAndEffectiveReceipt]

end GermanLegalLean.BGB.PartnershipExternalRepresentation
