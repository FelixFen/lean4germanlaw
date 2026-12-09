import GermanLegalLean.Statutes.BGB.PerformanceBreach

namespace GermanLegalLean.BGB.AssociationOffices

open PerformanceBreach (Occurrence Record)

abbrev emergencySource := "bgb.29.1.emergency-appointment"
abbrev authorizationSource := "bgb.30.1.special-representation-bylaws"
abbrev representativeScopeSource := "bgb.30.2.special-representative-scope"
abbrev organizationLiabilitySource := "bgb.31.1.association-liable-for-organ"
abbrev organProtectionSource := "bgb.31a.1.1.organ-liability-limitation"
abbrev memberAsClaimantSource := "bgb.31a.1.2.member-as-claimant"
abbrev organBurdenSource := "bgb.31a.1.3.organ-burden-of-proof"
abbrev organReleaseSource := "bgb.31a.2.1.organ-release"
abbrev organReleaseExceptionSource := "bgb.31a.2.2.organ-release-exception"
abbrev memberProtectionSource := "bgb.31b.1.1.member-liability-limitation"
abbrev memberBurdenSource := "bgb.31b.1.2.member-burden-of-proof"
abbrev memberReleaseSource := "bgb.31b.2.1.member-release"
abbrev memberReleaseExceptionSource := "bgb.31b.2.2.member-release-exception"

inductive Effect where
  | courtMustFillVacancy | emergencyAppointmentReported | bylawsCanProvideRepresentative
  | representativeHasUsualPower | associationLiableForActor | protectedFromOrdinaryNegligence
  | heightenedFaultRelevant | burdenOnClaimant | entitlementToRelease | releaseExcluded
  deriving BEq, Repr

def Effect.text : Effect → String
  | .courtMustFillVacancy => "Auf Antrag sind die fehlenden erforderlichen Vorstandsmitglieder bis zur Behebung des Mangels zu bestellen."
  | .emergencyAppointmentReported => "Die konkret bezeichnete Notbestellung durch das zuständige Amtsgericht ist belegt."
  | .bylawsCanProvideRepresentative => "Die Satzung kann für einen bezeichneten Geschäftskreis besondere Vertreter neben dem Vorstand vorsehen."
  | .representativeHasUsualPower => "Die Vertretungsmacht umfasst im Zweifel das bezeichnete gewöhnliche Rechtsgeschäft des zugewiesenen Geschäftskreises."
  | .associationLiableForActor => "Der Verein ist im bezeichneten Umfang für den durch das Organhandeln verursachten Drittschaden verantwortlich."
  | .protectedFromOrdinaryNegligence => "Die bezeichnete Innenhaftung setzt Vorsatz oder grobe Fahrlässigkeit voraus."
  | .heightenedFaultRelevant => "Die belegte erhöhte Verschuldensstufe überwindet die bezeichnete Haftungsbegrenzung."
  | .burdenOnClaimant => "Die Beweislast zum Vorsatz oder zur groben Fahrlässigkeit liegt beim bezeichneten Anspruchsteller."
  | .entitlementToRelease => "Der bezeichnete Vertreter oder das Mitglied kann vom Verein Befreiung von dieser Drittverbindlichkeit verlangen."
  | .releaseExcluded => "Vorsatz oder grobe Fahrlässigkeit schließen den Freistellungsanspruch in dieser Beziehung aus."

structure EmergencyOrder where
  event : Occurrence
  competentSeatRegistryCourt : Evidence := .unknown
  addressesActualVacancy : Evidence := .unknown
  deriving Repr

structure EmergencyFacts where
  association : String
  asOf : Tick
  missingNecessaryMembers : Evidence := .unknown
  urgency : Evidence := .unknown
  petition : Record Occurrence := {}
  petitionByInterestedPerson : Evidence := .unknown
  court : String
  courtForSeatRegistryAtDecision : Evidence := .unknown
  order : Record EmergencyOrder := {}
  deriving Repr

def emergencyRules (f : EmergencyFacts) : List (Branch Effect) :=
  let applicant := f.petition.guard "Antrag eines Beteiligten" [emergencySource]
    (·.observed f.asOf "Antrag zur Behebung der bezeichneten Vakanz" [emergencySource])
  let jurisdiction := Guard.all [.check "Verein und Amtsgericht sind bestimmt" (!f.association.isEmpty && !f.court.isEmpty),
    .fact "Amtsgericht führt für den Sitzbezirk das Vereinsregister"
      f.courtForSeatRegistryAtDecision [emergencySource]]
  let duty := Guard.all [jurisdiction, applicant,
    .fact "Antragsteller ist Beteiligter" f.petitionByInterestedPerson [emergencySource],
    .fact "Die für den konkreten Vorstand erforderlichen Mitglieder fehlen" f.missingNecessaryMembers [emergencySource],
    .fact "Dringender Fall zur Behebung der Vakanz" f.urgency [emergencySource]]
  let ordered := f.order.guard "Notbestellung bis zur Behebung des Mangels" [emergencySource] fun order => .all [
    order.event.observed f.asOf "Notbestellung" [emergencySource],
    .fact "Bestellendes Gericht war für das Vereinsregister des Sitzbezirks zuständig"
      order.competentSeatRegistryCourt [emergencySource],
    .fact "Wirksame Bestellung bezieht sich auf die konkrete Vakanz und die bezeichnete Übergangszeit"
      order.addressesActualVacancy [emergencySource]]
  [⟨"registry-court-duty-to-fill-urgent-vacancy", [emergencySource], f.association, .courtMustFillVacancy, duty, none⟩,
   ⟨"emergency-appointment-observed", [emergencySource], f.association, .emergencyAppointmentReported,
    .all [.check "Verein identifiziert" (!f.association.isEmpty), ordered], f.order.selected.map (·.event.atTime)⟩]

structure RepresentativeFacts where
  association : String
  representative : String
  matter : String
  asOf : Tick
  qualifyingAssociation : Evidence := .unknown
  bylawsProvideSeparateRepresentative : Evidence := .unknown
  appointment : Record Occurrence := {}
  assignedSectorDetermined : Evidence := .unknown
  stillAuthorizedAtAct : Evidence := .unknown
  usualTransactionOfSector : Evidence := .unknown
  contraryScopeDetermined : Evidence := .unknown
  act : Occurrence
  deriving Repr

def representativeRules (f : RepresentativeFacts) : List (Branch Effect) :=
  let authorization := Guard.all [
    .check "Bezeichneter Verein ist bestimmt" (!f.association.isEmpty),
    .fact "Bezeichneter Verband ist ein Verein im erfassten Normenausschnitt" f.qualifyingAssociation [authorizationSource]]
  let scope := Guard.all [authorization,
    .fact "Satzung sieht besondere Vertreter für einen konkreten Geschäftskreis vor"
      f.bylawsProvideSeparateRepresentative [authorizationSource],
    .check "Besonderer Vertreter und Rechtsgeschäft sind bestimmt" (!f.representative.isEmpty && !f.matter.isEmpty),
    f.act.observed f.asOf "Rechtsgeschäft im bezeichneten Geschäftskreis" [representativeScopeSource],
    f.appointment.guard "Bestellung zum besonderen Vertreter" [representativeScopeSource]
      (·.observed f.act.atTime "Bestellung bei oder vor dem Rechtsgeschäft" [representativeScopeSource]),
    .fact "Die Bestellung galt bei diesem Geschäft fort" f.stillAuthorizedAtAct [representativeScopeSource],
    .fact "Zugewiesener Geschäftskreis ist rechtlich bestimmt" f.assignedSectorDetermined [representativeScopeSource],
    .fact "Rechtsgeschäft kommt in diesem Geschäftskreis gewöhnlich vor" f.usualTransactionOfSector [representativeScopeSource],
    .deny (.fact "Ein abweichender rechtlicher Umfang ist für diesen Vertreter bestimmt"
      f.contraryScopeDetermined [representativeScopeSource])]
  [⟨"bylaws-create-office-of-special-representative", [authorizationSource], f.association,
      .bylawsCanProvideRepresentative, authorization, none⟩,
   ⟨"special-representative-usual-transaction", [representativeScopeSource], f.matter,
      .representativeHasUsualPower, scope, some f.act.atTime⟩]

inductive Role where
  | board | memberOfBoard | constitutionalRepresentative | other | unknown | disputed
  deriving Repr

structure OrganizationDamage where
  association : String
  victim : String
  damage : String
  asOf : Tick
  role : Role := .unknown
  actingWithinAssignedFunctions : Evidence := .unknown
  thirdPartyInThisRelationship : Evidence := .unknown
  action : Occurrence
  harmAt : Option Tick := none
  actionRequiresCompensation : Evidence := .unknown
  causedHarm : Evidence := .unknown
  deriving Repr

def organizationLiabilityRule (f : OrganizationDamage) : Branch Effect :=
  let sources := [organizationLiabilitySource]
  ⟨"organization-answers-for-organ-damage", sources, f.damage, .associationLiableForActor, .all [
    .check "Verein, geschädigter Dritter und bezeichnete Schadensposition sind bestimmt"
      (!f.association.isEmpty && !f.victim.isEmpty && !f.damage.isEmpty && f.association != f.victim),
    f.action.observed f.asOf "Zum Schadensersatz verpflichtende Handlung" sources,
    .fact "Vorstand, Vorstandsmitglied oder anderer verfassungsmäßig berufener Vertreter" (match f.role with
      | .board | .memberOfBoard | .constitutionalRepresentative => .yes | .other => .no
      | .unknown => .unknown | .disputed => .disputed) sources,
    .fact "Akteur handelte in Ausführung der ihm zustehenden Verrichtungen" f.actingWithinAssignedFunctions sources,
    .fact "Geschädigter ist Dritter im Sinne dieser Haftungsregel" f.thirdPartyInThisRelationship sources,
    .fact "Handlung verpflichtet gegenüber dem bezeichneten Dritten zum Schadensersatz" f.actionRequiresCompensation sources,
    .fact "Gerade diese Handlung verursacht den bezeichneten Schaden" f.causedHarm sources,
    match f.harmAt with
    | none => .fact "Zeitpunkt des Schadensereignisses" .unknown sources
    | some time => .check "Schaden liegt zwischen Handlung und Bewertung" (f.action.atTime ≤ time && time ≤ f.asOf)],
   f.harmAt⟩

inductive Claimant where
  | association | member | externalParty | unknown | disputed
  deriving BEq, Repr

structure ProtectedConduct where
  actor : String
  association : String
  damage : String
  claimant : Claimant
  asOf : Tick
  damageEvent : Occurrence
  organOrSpecialRepresentative : Evidence := .unknown
  associationMember : Evidence := .unknown
  actsWithinOrganDuties : Evidence := .unknown
  entrustedMemberTaskWithinBylaws : Evidence := .unknown
  unpaid : Evidence := .unknown
  annualCompensationInCents : Option Nat := none
  annualCompensationDetermined : Evidence := .unknown
  causedDamage : Evidence := .unknown
  intent : Evidence := .unknown
  grossNegligence : Evidence := .unknown
  elevatedFaultDisputed : Evidence := .unknown
  liableToAnotherForThisDamage : Evidence := .unknown
  deriving Repr

def ProtectedConduct.protectedCompensation (f : ProtectedConduct) (source : String) : Guard :=
  let provedPositiveCompensation := f.annualCompensationDetermined == .yes && f.annualCompensationInCents.any (· != 0)
  let contradictsUnpaid := f.unpaid == .yes && provedPositiveCompensation
  let unpaid := Guard.fact "Tätigkeit ist unentgeltlich" f.unpaid [source]
  let unpaid := if f.unpaid == .unknown then
    Guard.all [unpaid, .check "Die Jahresvergütung ergibt keinen belegten positiven Betrag" !provedPositiveCompensation]
    else unpaid
  .all [
    .fact "Vereinbarkeit der Angaben zu Unentgeltlichkeit und Jahresvergütung"
      (if contradictsUnpaid then .disputed else .yes) [source],
    .any [unpaid,
      .all [.fact "Jährliche Vergütung für diese Tätigkeit ist rechtlich bestimmt" f.annualCompensationDetermined [source],
        match f.annualCompensationInCents with
        | none => .fact "Betrag der Jahresvergütung" .unknown [source]
        | some cents => .check s!"Vergütung beträgt {cents} Cent jährlich und übersteigt 3.300 Euro nicht" (cents ≤ 330000)]]]

def ProtectedConduct.claimantIs (f : ProtectedConduct) (expected : Claimant) (source : String) : Guard :=
  .fact "Der Anspruch wird gegen den Handelnden in der bezeichneten Beteiligtenrolle geltend gemacht" (match f.claimant with
    | .unknown => .unknown | .disputed => .disputed
    | claimant => if claimant == expected then .yes else .no) [source]

def ProtectedConduct.elevatedFault (f : ProtectedConduct) (source : String) : Guard := .any [
  .fact "Vorsätzliche Verursachung des bezeichneten Schadens" f.intent [source],
  .fact "Grob fahrlässige Verursachung des bezeichneten Schadens" f.grossNegligence [source]]

def ProtectedConduct.scope (f : ProtectedConduct) (source : String) : Guard := .all [
  .check "Handelnder, Verein und konkreter Schaden sind bestimmt"
    (!f.actor.isEmpty && !f.association.isEmpty && !f.damage.isEmpty && f.actor != f.association),
  f.damageEvent.observed f.asOf "Schadensereignis" [source],
  f.protectedCompensation source]

def protectedConductRules (f : ProtectedConduct) : List (Branch Effect) :=
  let organ := Guard.all [f.scope organProtectionSource,
    .fact "Handelnder ist Organmitglied oder besonderer Vertreter" f.organOrSpecialRepresentative [organProtectionSource],
    .fact "Betroffene Handlung dient der Wahrnehmung dieser Pflichten" f.actsWithinOrganDuties [organProtectionSource]]
  let member := Guard.all [f.scope memberProtectionSource,
    .fact "Handelnder ist Vereinsmitglied" f.associationMember [memberProtectionSource],
    .fact "Betroffene Handlung dient einer übertragenen satzungsgemäßen Vereinsaufgabe"
      f.entrustedMemberTaskWithinBylaws [memberProtectionSource]]
  let inAssociation := Guard.all [organ, f.claimantIs .association organProtectionSource]
  let inMembership := Guard.all [organ, f.claimantIs .member memberAsClaimantSource]
  let memberInternal := Guard.all [member, f.claimantIs .association memberProtectionSource]
  let disputed := fun source => Guard.fact "Der erhöhte Verschuldensgrad ist für diesen Schaden streitig"
    f.elevatedFaultDisputed [source]
  let caused := fun source => Guard.fact "Gerade der Handelnde verursachte den konkreten Schaden" f.causedDamage [source]
  let third := fun source => Guard.all [.deny (f.claimantIs .association source),
    .fact "Handelnder ist einer anderen Partei zum Ersatz gerade dieses Schadens verpflichtet"
      f.liableToAnotherForThisDamage [source], caused source]
  let organThird := Guard.all [organ, third organReleaseSource]
  let memberThird := Guard.all [member, third memberReleaseSource]
  [⟨"organ-limited-liability-toward-association", [organProtectionSource], f.damage,
      .protectedFromOrdinaryNegligence, .all [inAssociation, caused organProtectionSource], none⟩,
   ⟨"organ-limited-liability-toward-member", [memberAsClaimantSource], f.damage,
      .protectedFromOrdinaryNegligence, .all [inMembership, caused memberAsClaimantSource], none⟩,
   ⟨"member-limited-liability-toward-association", [memberProtectionSource], f.damage,
      .protectedFromOrdinaryNegligence, .all [memberInternal, caused memberProtectionSource], none⟩,
   ⟨"organ-elevated-fault-proven", [organProtectionSource, memberAsClaimantSource], f.damage,
      .heightenedFaultRelevant, .all [.any [inAssociation, inMembership], caused organProtectionSource,
        f.elevatedFault organProtectionSource], none⟩,
   ⟨"member-elevated-fault-proven", [memberProtectionSource], f.damage,
      .heightenedFaultRelevant, .all [memberInternal, caused memberProtectionSource, f.elevatedFault memberProtectionSource], none⟩,
   ⟨"organ-claimant-bears-burden", [organBurdenSource], f.damage,
      .burdenOnClaimant, .all [.any [inAssociation, inMembership], disputed organBurdenSource], none⟩,
   ⟨"member-claimant-bears-burden", [memberBurdenSource, organBurdenSource], f.damage,
      .burdenOnClaimant, .all [memberInternal, disputed memberBurdenSource], none⟩,
   ⟨"organ-release-for-third-party-liability", [organReleaseSource], f.damage,
      .entitlementToRelease, .all [organThird, .deny (f.elevatedFault organReleaseExceptionSource)], none⟩,
   ⟨"member-release-for-third-party-liability", [memberReleaseSource], f.damage,
      .entitlementToRelease, .all [memberThird, .deny (f.elevatedFault memberReleaseExceptionSource)], none⟩,
   ⟨"organ-release-except-elevated-fault", [organReleaseExceptionSource], f.damage,
      .releaseExcluded, .all [organThird, f.elevatedFault organReleaseExceptionSource], none⟩,
   ⟨"member-release-except-elevated-fault", [memberReleaseExceptionSource], f.damage,
      .releaseExcluded, .all [memberThird, f.elevatedFault memberReleaseExceptionSource], none⟩]


private def dated (label : String) (time : Tick) : Occurrence := ⟨label, time, .yes⟩
private def only (item : α) : Record α := ⟨some item, .yes⟩
private def noneRecorded : Record α := { closed := .yes }

def demoVacancy : EmergencyFacts := {
  association := "Verein V", asOf := 20, missingNecessaryMembers := .yes, urgency := .yes,
  petition := only (dated "Antrag eines Beteiligten" 8), petitionByInterestedPerson := .yes,
  court := "Amtsgericht X", courtForSeatRegistryAtDecision := .yes,
  order := only ⟨dated "Auf die Vakanz beschränkte Bestellung" 17, .yes, .yes⟩ }

def demoSpecial : RepresentativeFacts := {
  association := "Verein V", representative := "Vertreter R", matter := "Gewöhnliches Geschäft G", asOf := 20,
  qualifyingAssociation := .yes, bylawsProvideSeparateRepresentative := .yes,
  appointment := only (dated "Bestellung zum besonderen Vertreter" 6),
  assignedSectorDetermined := .yes, stillAuthorizedAtAct := .yes, usualTransactionOfSector := .yes,
  contraryScopeDetermined := .no, act := dated "Abschluss des Geschäftes G" 15 }

def demoDamage : OrganizationDamage := {
  association := "Verein V", victim := "Dritter D", damage := "Schaden S", asOf := 20, role := .memberOfBoard,
  actingWithinAssignedFunctions := .yes, thirdPartyInThisRelationship := .yes,
  action := dated "Handlung des Vorstandsmitglieds" 10, harmAt := some 15, actionRequiresCompensation := .yes,
  causedHarm := .yes }

def demoOrgan : ProtectedConduct := {
  actor := "Organmitglied O", association := "Verein V", damage := "Schadensposition X", claimant := .association,
  asOf := 20, damageEvent := dated "Von O verursachter Schaden" 15, organOrSpecialRepresentative := .yes,
  associationMember := .no, actsWithinOrganDuties := .yes, entrustedMemberTaskWithinBylaws := .no,
  annualCompensationInCents := some 330000, annualCompensationDetermined := .yes,
  unpaid := .no, causedDamage := .yes, intent := .unknown, grossNegligence := .unknown,
  elevatedFaultDisputed := .yes, liableToAnotherForThisDamage := .no }

def demoMember : ProtectedConduct := { demoOrgan with
  actor := "Vereinsmitglied M", organOrSpecialRepresentative := .no, associationMember := .yes,
  actsWithinOrganDuties := .no, entrustedMemberTaskWithinBylaws := .yes,
  unpaid := .yes, annualCompensationInCents := none, annualCompensationDetermined := .unknown }

def demoOrganRelease : ProtectedConduct := { demoOrgan with
  claimant := .externalParty, liableToAnotherForThisDamage := .yes, intent := .no, grossNegligence := .no,
  elevatedFaultDisputed := .no }

def demoMemberRelease : ProtectedConduct := { demoMember with
  claimant := .externalParty, liableToAnotherForThisDamage := .yes, intent := .no, grossNegligence := .no,
  elevatedFaultDisputed := .no }

def has (branches : List (Branch Effect)) (effect : Effect) : Bool :=
  (supportedBranches branches).any (·.outcome == effect)

def held (branches : List (Branch Effect)) (id : String) : Bool :=
  (supportedBranches branches).any (·.id == id)

def unresolved (branches : List (Branch Effect)) (id : String) : Bool :=
  branches.any fun branch => branch.id == id && !branch.supported && !branch.guard.established false

theorem emergencyCourtDutySeparateFromOrder :
    has (emergencyRules demoVacancy) .courtMustFillVacancy = true ∧
    has (emergencyRules { demoVacancy with asOf := 16 }) .courtMustFillVacancy = true ∧
    has (emergencyRules { demoVacancy with asOf := 16 }) .emergencyAppointmentReported = false ∧
    has (emergencyRules { demoVacancy with urgency := .no }) .courtMustFillVacancy = false ∧
    has (emergencyRules { demoVacancy with petition := noneRecorded }) .courtMustFillVacancy = false ∧
    has (emergencyRules { demoVacancy with courtForSeatRegistryAtDecision := .no }) .courtMustFillVacancy = false := by decide

theorem specialRepresentativeActsWithinOrdinaryAssignedSector :
    has (representativeRules demoSpecial) .representativeHasUsualPower = true ∧
    has (representativeRules { demoSpecial with bylawsProvideSeparateRepresentative := .no })
      .bylawsCanProvideRepresentative = true ∧
    has (representativeRules { demoSpecial with bylawsProvideSeparateRepresentative := .no })
      .representativeHasUsualPower = false ∧
    has (representativeRules { demoSpecial with usualTransactionOfSector := .no }) .representativeHasUsualPower = false ∧
    has (representativeRules { demoSpecial with contraryScopeDetermined := .yes }) .representativeHasUsualPower = false ∧
    has (representativeRules { demoSpecial with appointment := only (dated "Spätere Bestellung" 16) })
      .representativeHasUsualPower = false := by decide

theorem associationLiabilityTracksAssignedActivityAndDamage :
    (organizationLiabilityRule demoDamage).supported = true ∧
    (organizationLiabilityRule { demoDamage with role := .constitutionalRepresentative }).supported = true ∧
    (organizationLiabilityRule { demoDamage with actingWithinAssignedFunctions := .no }).supported = false ∧
    (organizationLiabilityRule { demoDamage with thirdPartyInThisRelationship := .no }).supported = false ∧
    (organizationLiabilityRule { demoDamage with harmAt := some 9 }).supported = false := by decide

theorem statutoryCompensationLimitAndProtectedClaimants :
    held (protectedConductRules demoOrgan) "organ-limited-liability-toward-association" = true ∧
    held (protectedConductRules { demoOrgan with claimant := .member }) "organ-limited-liability-toward-member" = true ∧
    has (protectedConductRules { demoOrgan with annualCompensationInCents := some 330001 })
      .protectedFromOrdinaryNegligence = false ∧
    unresolved (protectedConductRules { demoOrgan with unpaid := .unknown, annualCompensationInCents := some 330001 })
      "organ-limited-liability-toward-association" = false ∧
    has (protectedConductRules { demoOrgan with claimant := .externalParty }) .protectedFromOrdinaryNegligence = false ∧
    has (protectedConductRules demoMember) .protectedFromOrdinaryNegligence = true ∧
    has (protectedConductRules { demoMember with claimant := .member }) .protectedFromOrdinaryNegligence = false ∧
    has (protectedConductRules { demoMember with entrustedMemberTaskWithinBylaws := .no })
      .protectedFromOrdinaryNegligence = false := by decide

theorem burdenAndElevatedFaultAreIndependentFindings :
    held (protectedConductRules demoOrgan) "organ-claimant-bears-burden" = true ∧
    held (protectedConductRules { demoOrgan with claimant := .member }) "organ-claimant-bears-burden" = true ∧
    held (protectedConductRules demoMember) "member-claimant-bears-burden" = true ∧
    held (protectedConductRules { demoOrgan with causedDamage := .unknown }) "organ-claimant-bears-burden" = true ∧
    held (protectedConductRules { demoMember with causedDamage := .unknown }) "member-claimant-bears-burden" = true ∧
    has (protectedConductRules demoOrgan) .heightenedFaultRelevant = false ∧
    has (protectedConductRules { demoOrgan with grossNegligence := .yes }) .heightenedFaultRelevant = true ∧
    has (protectedConductRules { demoOrgan with elevatedFaultDisputed := .no }) .burdenOnClaimant = false := by decide

theorem inconsistentCompensationEvidenceDoesNotSupportProtection :
    unresolved (protectedConductRules { demoOrgan with unpaid := .yes })
      "organ-limited-liability-toward-association" = true := by decide

theorem releaseRequiresDutyToAnotherAndExcusableConduct :
    has (protectedConductRules demoOrgan) .entitlementToRelease = false ∧
    held (protectedConductRules demoOrganRelease) "organ-release-for-third-party-liability" = true ∧
    held (protectedConductRules demoMemberRelease) "member-release-for-third-party-liability" = true ∧
    has (protectedConductRules { demoOrganRelease with intent := .yes }) .entitlementToRelease = false ∧
    held (protectedConductRules { demoOrganRelease with intent := .yes }) "organ-release-except-elevated-fault" = true ∧
    held (protectedConductRules { demoMemberRelease with grossNegligence := .yes }) "member-release-except-elevated-fault" = true ∧
    unresolved (protectedConductRules { demoOrganRelease with intent := .unknown })
      "organ-release-for-third-party-liability" = true := by decide

private def demoCase (id description : String) (branches : List (Branch Effect)) (now : Tick := 20) : PackageCase := {
  id := s!"ao-{id}", description, findings := branches.map (Branch.map Effect.text), asOf := some now }

def package : Package := {
  id := "association-offices", title := "Notbestellung, besondere Vertreter und Vereinshaftung",
  cases := [
    demoCase "vacancy" "Ein Beteiligter stellt im dringenden Fall mit fehlenden Vorstandsmitgliedern einen Antrag beim zuständigen Gericht."
      (emergencyRules demoVacancy),
    demoCase "vacancy-before-order" "Die Notbestellung liegt erst nach dem gewählten Bewertungszeitpunkt."
      (emergencyRules { demoVacancy with asOf := 16 }) 16,
    demoCase "vacancy-court-open" "Antrag und Dringlichkeit sind belegt. Die Zuständigkeit des angegebenen Gerichts bleibt offen."
      (emergencyRules { demoVacancy with courtForSeatRegistryAtDecision := .unknown, order := {} }),
    demoCase "special-office" "Ein bestellter besonderer Vertreter führt ein für seinen Geschäftskreis gewöhnliches Geschäft aus."
      (representativeRules demoSpecial),
    demoCase "special-absent" "Der Verein hat von der Möglichkeit eines besonderen Vertreters in seiner Satzung keinen Gebrauch gemacht."
      (representativeRules { demoSpecial with bylawsProvideSeparateRepresentative := .no }),
    demoCase "special-stranger" "Das Geschäft liegt außerhalb der gewöhnlichen Geschäfte des zugewiesenen Kreises."
      (representativeRules { demoSpecial with usualTransactionOfSector := .no }),
    demoCase "special-late" "Der besondere Vertreter wird nach dem bezeichneten Geschäft bestellt."
      (representativeRules { demoSpecial with appointment := only (dated "Spätere Bestellung" 16) }),
    demoCase "organization" "Ein Vorstandsmitglied verursacht in Ausführung seiner Aufgaben einen ersatzpflichtigen Drittschaden."
      [organizationLiabilityRule demoDamage],
    demoCase "organization-private" "Der Schaden entsteht nur bei Gelegenheit der Vorstandstätigkeit."
      [organizationLiabilityRule { demoDamage with actingWithinAssignedFunctions := .no }],
    demoCase "organization-date" "Der bezeichnete Schaden liegt vor der als ursächlich bezeichneten Handlung."
      [organizationLiabilityRule { demoDamage with harmAt := some 9 }],
    demoCase "organ-threshold" "Ein Organmitglied erhält genau 3.300 Euro jährlich. Über den erhöhten Verschuldensgrad wird gestritten."
      (protectedConductRules demoOrgan),
    demoCase "organ-over-threshold" "Die festgestellte Jahresvergütung liegt einen Cent über der gesetzlichen Grenze."
      (protectedConductRules { demoOrgan with unpaid := .unknown, annualCompensationInCents := some 330001 }),
    demoCase "compensation-disputed" "Positive Vergütung und Unentgeltlichkeit sind für dieselbe Tätigkeit zugleich belegt."
      (protectedConductRules { demoOrgan with unpaid := .yes }),
    demoCase "organ-causation-disputed" "Die qualifizierte Verursachung des Schadens ist ungeklärt und umstritten."
      (protectedConductRules { demoOrgan with causedDamage := .unknown }),
    demoCase "organ-member-claimant" "Ein Vereinsmitglied macht gegen das Organmitglied Ersatzansprüche geltend."
      (protectedConductRules { demoOrgan with claimant := .member }),
    demoCase "member-unpaid" "Ein unentgeltlich tätiges Mitglied nimmt eine übertragene satzungsgemäße Aufgabe wahr."
      (protectedConductRules demoMember),
    demoCase "member-burden-open" "Die zugerechnete Vereinsaufgabe ist ungeklärt."
      (protectedConductRules { demoMember with entrustedMemberTaskWithinBylaws := .unknown }),
    demoCase "organ-release" "Das Organmitglied haftet nach gesonderter Feststellung einem Dritten. Erhöhtes Verschulden ist ausgeschlossen."
      (protectedConductRules demoOrganRelease),
    demoCase "organ-release-except" "Das Organmitglied verursacht den Schaden vorsätzlich."
      (protectedConductRules { demoOrganRelease with intent := .yes }),
    demoCase "organ-release-open" "Ob das Organmitglied vorsätzlich handelt, bleibt ungeklärt."
      (protectedConductRules { demoOrganRelease with intent := .unknown }),
    demoCase "member-release" "Das Mitglied haftet einem Dritten wegen Wahrnehmung einer übertragenen Vereinsaufgabe."
      (protectedConductRules demoMemberRelease),
    demoCase "member-release-except" "Das Vereinsmitglied verursacht den bezeichneten Drittschaden grob fahrlässig."
      (protectedConductRules { demoMemberRelease with grossNegligence := .yes })] }

end GermanLegalLean.BGB.AssociationOffices
