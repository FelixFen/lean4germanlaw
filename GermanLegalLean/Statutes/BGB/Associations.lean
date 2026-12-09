import GermanLegalLean.Statutes.BGB.PerformanceBreach

namespace GermanLegalLean.BGB.Associations

open PerformanceBreach (Occurrence Record)

abbrev registerSource := "bgb.21.1.registered-association"
abbrev grantSource := "bgb.22.1.state-grant"
abbrev grantCompetenceSource := "bgb.22.2.seat-state-competence"
abbrev seatSource := "bgb.24.1.seat-and-management"
abbrev constitutionSource := "bgb.25.1.association-constitution"
abbrev boardDutySource := "bgb.26.1.1.board-required"
abbrev boardRepSource := "bgb.26.1.2.legal-representation"
abbrev boardRestrictionSource := "bgb.26.1.3.third-party-restriction"
abbrev majoritySource := "bgb.26.2.1.board-majority"
abbrev addressSource := "bgb.26.2.2.address-to-board-member"
abbrev appointmentSource := "bgb.27.1.1.member-appointment"
abbrev recallSource := "bgb.27.2.1.recall"
abbrev compensationSource := "bgb.27.2.1.compensation-unaffected"
abbrev importantReasonSource := "bgb.27.2.2.important-reason"
abbrev mandateSource := "bgb.27.3.1.mandate-reference"
abbrev unpaidSource := "bgb.27.3.2.unpaid-by-default"

inductive Effect where
  | legalCapacity | stateGrantCompetence | seat | bylawsGovern | mustHaveBoard | boardRepresenting
  | powerCanBeRestricted | restrictionApplies | actBySoleBoard | actByBoardMajority | addressToOneMemberSuffices
  | appointed | recallPermitted | compensationPreserved | mandateRulesApply | unpaidBoard
  deriving BEq, Repr

def Effect.text : Effect → String
  | .legalCapacity => "Der bezeichnete Verein erlangt auf diesem Weg Rechtsfähigkeit."
  | .stateGrantCompetence => "Die Entscheidung über die staatliche Verleihung gehört zum bezeichneten Sitzland."
  | .seat => "Der bezeichnete Ort ist der Sitz des Vereins."
  | .bylawsGovern => "Für diese Verfassungsfrage bestimmt die Vereinssatzung den Regelungsinhalt."
  | .mustHaveBoard => "Der Verein muss einen Vorstand haben."
  | .boardRepresenting => "Der Vorstand ist gesetzlicher Vertreter bei gerichtlichen und außergerichtlichen Handlungen."
  | .powerCanBeRestricted => "Die Satzung kann die Vertretungsmacht mit Wirkung gegen Dritte beschränken."
  | .restrictionApplies => "Die konkret bezeichnete Satzungsbeschränkung ist gegenüber dem Dritten beachtlich."
  | .actBySoleBoard => "Das einzige wirksam bestellte Vorstandsmitglied vertritt den Verein allein."
  | .actByBoardMajority => "Die belegte Mehrheit vertritt den Verein bei der bezeichneten Handlung."
  | .addressToOneMemberSuffices => "Die Abgabe gegenüber dem bezeichneten Vorstandsmitglied genügt für die Adressatenwahl."
  | .appointed => "Die Bestellung durch Beschluss der Mitgliederversammlung ist im geprüften Ausschnitt erfolgt."
  | .recallPermitted => "Die Bestellung kann unter den bezeichneten Voraussetzungen widerrufen werden."
  | .compensationPreserved => "Der Widerruf der Bestellung lässt den bezeichneten vertragsmäßigen Vergütungsanspruch unberührt."
  | .mandateRulesApply => "Auf die Geschäftsführung sind §§ 664–670 entsprechend anzuwenden."
  | .unpaidBoard => "Die Vorstandstätigkeit ist nach der anwendbaren Regel unentgeltlich."

structure Place where
  municipality : String
  state : String
  deriving Repr

def Place.identified (place : Place) : Guard := .check s!"Ort {place.municipality} und Land {place.state} sind identifiziert"
  (!place.municipality.isEmpty && !place.state.isEmpty)

structure LocationFacts where
  administeredIn : Option Place := none
  designatedSeat : Option Place := none
  differentSeatLegallyDetermined : Evidence := .unknown
  deriving Repr

def LocationFacts.routes (f : LocationFacts) : List (Option Place × Guard) :=
  let designated := Guard.fact "Ein anderer Vereinssitz ist wirksam bestimmt"
    f.differentSeatLegallyDetermined [seatSource]
  let described := fun place => match place with
    | some (present : Place) => present.identified
    | none => Guard.fact "Maßgeblicher Sitzort und Land festgestellt" .unknown [seatSource]
  [(f.designatedSeat, .all [designated, described f.designatedSeat]),
   (f.administeredIn, .all [.deny designated, described f.administeredIn])]

structure StateGrant where
  state : String
  event : Occurrence
  hasRequiredGrantQuality : Evidence := .unknown
  locationAtGrant : LocationFacts := {}
  deriving Repr

structure AssociationFacts where
  association : String
  asOf : Tick
  qualifyingAssociation : Evidence := .unknown
  economicBusinessPurpose : Evidence := .unknown
  specialFederalRuleExists : Evidence := .unknown
  location : LocationFacts := {}
  registration : Record Occurrence := {}
  registeredWithCompetentCourt : Evidence := .unknown
  grant : Record StateGrant := {}
  legalCapacityFromOtherRule : Evidence := .unknown
  applicableSubsequentBGBRule : Evidence := .unknown
  relevantBylawsIdentified : Evidence := .unknown
  deriving Repr

def AssociationFacts.scope (f : AssociationFacts) : Guard := .all [
  .check "Bezeichneter Verein identifiziert" (!f.association.isEmpty),
  .fact "Bezeichneter Verband ist rechtlich als Verein eingeordnet" f.qualifyingAssociation]

def AssociationFacts.economic (f : AssociationFacts) : Guard :=
  .fact "Vereinszweck ist auf einen wirtschaftlichen Geschäftsbetrieb gerichtet"
    f.economicBusinessPurpose [registerSource, grantSource]

def AssociationFacts.publicGrantScope (f : AssociationFacts) : Guard := .all [
  f.scope, f.economic,
  .deny (.fact "Besondere bundesgesetzliche Vorschriften regeln den Erwerb der Rechtsfähigkeit"
    f.specialFederalRuleExists [grantSource])]

def AssociationFacts.registered (f : AssociationFacts) : Guard := .all [f.scope, .deny f.economic,
  f.registration.guard "Eintragung des bestimmten Vereins" [registerSource] (·.observed f.asOf "Eintragung im Vereinsregister" [registerSource]),
  .fact "Eintragung erfolgte für diesen Verein im Vereinsregister des zuständigen Amtsgerichts"
    f.registeredWithCompetentCourt [registerSource]]

def AssociationFacts.granted (f : AssociationFacts) : Guard := .all [f.publicGrantScope,
  f.grant.guard "Staatliche Verleihung der Rechtsfähigkeit" [grantSource] fun grant => .all [
    grant.event.observed f.asOf "Verleihung für den bezeichneten wirtschaftlichen Verein" [grantSource],
    .fact "Die bezeichnete Verleihung hat die gesetzlich erforderliche Qualität"
      grant.hasRequiredGrantQuality [grantSource],
    .any (grant.locationAtGrant.routes.map fun (place, qualifies) => .all [qualifies,
      match place with
      | some present => .check "Verleihung stammt aus dem Land des Vereinssitzes am Tag der Entscheidung"
          (present.state == grant.state)
      | none => .fact "Sitzland am Tag der Verleihung festgestellt" .unknown [grantCompetenceSource]])]]

def associationRules (f : AssociationFacts) : List (Branch Effect) :=
  let chiefly := f.location.routes.flatMap fun (place, qualifies) =>
    let subject := fun (description : Place → String) => f.association ++ (place.map (" in " ++ description ·)).getD ""
    [Branch.mk "association-seat" [seatSource] (subject (·.municipality)) .seat
      (.all [f.scope, qualifies]) none,
     ⟨"state-competent-for-grant", [grantCompetenceSource], subject (·.state),
      .stateGrantCompetence, .all [f.publicGrantScope, qualifies], none⟩]
  let capable := Guard.any [f.registered, f.granted,
    .fact "Andere geprüfte Entscheidungsgrundlage belegt Rechtsfähigkeit dieses Vereins"
      f.legalCapacityFromOtherRule [constitutionSource]]
  chiefly ++
    [⟨"non-business-association-registered", [registerSource], f.association, .legalCapacity, f.registered,
      f.registration.selected.map (·.atTime)⟩,
     ⟨"business-association-by-state-grant", [grantSource, grantCompetenceSource], f.association, .legalCapacity,
      f.granted, f.grant.selected.map (·.event.atTime)⟩,
     ⟨"bylaws-govern-remaining-constitution", [constitutionSource], f.association, .bylawsGovern,
      .all [f.scope, capable,
        .deny (.fact "Die konkrete Verfassungsfrage wird durch eine einschlägige nachfolgende Vorschrift bestimmt"
          f.applicableSubsequentBGBRule [constitutionSource]),
        .fact "Die Satzungsregel zur Verfassungsfrage ist konkret bezeichnet" f.relevantBylawsIdentified [constitutionSource]], none⟩]

inductive ActKind where
  | judicial | extrajudicial | incoming
  deriving BEq, Repr

structure BoardFacts where
  association : String
  asOf : Tick
  hasAssociation : Evidence := .unknown
  act : Occurrence
  kind : ActKind
  members : List String := []
  rosterComplete : Evidence := .unknown
  membershipEvidence : Evidence := .unknown
  participants : List String := []
  effectiveStatutoryOrBylawDeviation : Evidence := .unknown
  operativeRestrictionAgainstThirdParty : Evidence := .unknown
  matchesOperativeRestriction : Evidence := .unknown
  deriving Repr

def boardRules (f : BoardFacts) : List (Branch Effect) :=
  let subject := f.association
  let association := Guard.all [.check "Verein ist identifiziert" (!subject.isEmpty),
    .fact "Der bezeichnete Verband ist Verein und der erfasste Normenausschnitt anwendbar" f.hasAssociation [boardDutySource]]
  let lawfullyComposed := Guard.fact "Die bezeichneten Personen sind am Geschäft wirksame Vorstandsmitglieder"
    f.membershipEvidence [boardRepSource]
  let actObserved := f.act.observed f.asOf "Bezeichnete Handlung mit dem Vorstand" [boardRepSource]
  let concreteBoard := Guard.all [association, lawfullyComposed,
    .check "Bezeichnete Mitglieder sind identifiziert" (f.members.all (!·.isEmpty)),
    if f.members.isEmpty then .fact "Mindestens ein Vorstandsmitglied ist festgestellt"
        (absentEvidence f.rosterComplete) [boardRepSource] else .top]
  let identifiedAct := Guard.all [concreteBoard, actObserved]
  let incoming := Guard.check "Erklärung ist an den Verein gerichtet" (f.kind == .incoming)
  let restriction := Guard.fact "Bestimmte Satzungsbeschränkung ist gegenüber diesem Dritten wirksam"
    f.operativeRestrictionAgainstThirdParty [boardRestrictionSource]
  let accepts := Guard.any [.deny restriction,
    .all [restriction, .fact "Die konkrete Handlung hält den wirksamen Satzungsumfang ein"
      f.matchesOperativeRestriction [boardRestrictionSource]]]
  let distinctMembers := f.members.eraseDups
  let participating := distinctMembers.filter f.participants.contains
  let defaultActive := Guard.all [identifiedAct, .deny incoming,
    .fact "Mitgliederliste für den maßgeblichen Zeitpunkt ist vollständig" f.rosterComplete [majoritySource],
    .deny (.fact "Für die aktive Vertretung ist ein anderer wirksamer Modus bestimmt"
      f.effectiveStatutoryOrBylawDeviation [majoritySource]),
    accepts]
  let voting := Guard.all [defaultActive,
    .check "Mehrköpfiger Vorstand" (1 < distinctMembers.length),
    .check "Mehr als die Hälfte der Vorstandsmitglieder handelte mit" (2 * participating.length > distinctMembers.length)]
  let sole := Guard.all [defaultActive,
    .check "Der Vorstand besteht aus genau einer Person, die gehandelt hat"
      (distinctMembers.length == 1 && participating.length == 1)]
  let knownAddress := Guard.all [lawfullyComposed,
    .check "Ein tatsächliches Vorstandsmitglied ist unter den Adressaten"
      (participating.any (!·.isEmpty))]
  let possibleOtherAddress := Guard.all [
    .check "Ein benannter Adressat gehört nicht zu den bislang belegten Mitgliedern"
      (f.participants.any fun name => !name.isEmpty && !distinctMembers.contains name),
    .fact "Mitgliedschaft eines weiteren bezeichneten Adressaten"
      (absentEvidence f.rosterComplete) [addressSource]]
  [⟨"association-must-have-board", [boardDutySource], subject, .mustHaveBoard, association, none⟩,
   ⟨"lawful-board-is-legal-representative", [boardRepSource], subject, .boardRepresenting, concreteBoard, none⟩,
   ⟨"bylaws-can-limit-board-power", [boardRestrictionSource], subject, .powerCanBeRestricted, association, none⟩,
   ⟨"operative-restriction-of-board-power", [boardRestrictionSource], subject, .restrictionApplies,
    .all [identifiedAct, .deny incoming, restriction], none⟩,
   ⟨"acts-through-sole-board-member", [boardRepSource], subject, .actBySoleBoard, sole, some f.act.atTime⟩,
   ⟨"board-acts-by-majority", [majoritySource, boardRepSource], subject, .actByBoardMajority, voting, some f.act.atTime⟩,
   ⟨"address-declaration-to-board-member", [addressSource], subject, .addressToOneMemberSuffices,
    .all [association, actObserved, incoming, .any [knownAddress, possibleOtherAddress]],
    some f.act.atTime⟩]

structure OfficeFacts where
  association : String
  boardMember : String
  asOf : Tick
  membershipResolution : Record Occurrence := {}
  appointmentOtherwiseGoverned : Evidence := .unknown
  appointmentEstablishedForRecall : Evidence := .unknown
  holdsOfficeAtAssessment : Evidence := .unknown
  importantReasonRestriction : Evidence := .unknown
  grossBreachOfDuties : Evidence := .unknown
  unableToManageProperly : Evidence := .unknown
  otherImportantReason : Evidence := .unknown
  effectiveRecall : Record Occurrence := {}
  contractualCompensation : Evidence := .unknown
  managesForAssociation : Evidence := .unknown
  managementOtherwiseGoverned : Evidence := .unknown
  remunerationOtherwiseGoverned : Evidence := .unknown
  deriving Repr

def officeRules (f : OfficeFacts) : List (Branch Effect) :=
  let subject := s!"{f.boardMember} beim Verein {f.association}"
  let defined := Guard.check "Verein und ausgewähltes Vorstandsmitglied sind bestimmt"
    (!f.association.isEmpty && !f.boardMember.isEmpty)
  let ordinaryAppointment := Guard.all [defined,
    .deny (.fact "Bestellung wird wirksam abweichend geregelt" f.appointmentOtherwiseGoverned [appointmentSource]),
    f.membershipResolution.guard "Zuständiger Beschluss der Mitgliederversammlung zur Bestellung dieser Person"
      [appointmentSource] (·.observed f.asOf "Bestellungsbeschluss" [appointmentSource])]
  let currentlyAppointed := Guard.all [
    .fact "Die bezeichnete Person ist für die konkrete Frage noch im Amt" f.holdsOfficeAtAssessment [recallSource],
    .any [ordinaryAppointment, .fact "Andere wirksame Bestellung belegt"
      f.appointmentEstablishedForRecall [recallSource]]]
  let limited := Guard.fact "Satzung beschränkt den Widerruf wirksam auf einen wichtigen Grund"
    f.importantReasonRestriction [importantReasonSource]
  let reasons := Guard.any [
    .fact "Grobe Pflichtverletzung als wichtiger Grund belegt" f.grossBreachOfDuties [importantReasonSource],
    .fact "Unfähigkeit zur ordnungsmäßigen Geschäftsführung belegt" f.unableToManageProperly [importantReasonSource],
    .fact "Anderer wichtiger Grund rechtlich belegt" f.otherImportantReason [importantReasonSource]]
  let permitted := Guard.all [defined, currentlyAppointed, .any [.deny limited, .all [limited, reasons]]]
  let management := Guard.all [defined, currentlyAppointed,
    .fact "Es geht um die Geschäftsführung dieser Person für den Verein" f.managesForAssociation [mandateSource]]
  [⟨"members-appoint-board", [appointmentSource], subject, .appointed, ordinaryAppointment,
      f.membershipResolution.selected.map (·.atTime)⟩,
   ⟨"board-appointment-may-be-recalled", [recallSource], subject, .recallPermitted, permitted, none⟩,
   ⟨"important-reason-permits-recall", [importantReasonSource, recallSource], subject, .recallPermitted,
      .all [defined, currentlyAppointed, limited, reasons], none⟩,
   ⟨"recall-preserves-contractual-compensation", [compensationSource], subject, .compensationPreserved,
      .all [defined,
        f.effectiveRecall.guard "Wirksamer Widerruf dieser Bestellung" [compensationSource]
          (·.observed f.asOf "Wirksamer Widerruf" [compensationSource]),
        .fact "Betroffener Vergütungsanspruch beruht auf dem Vertrag und besteht im bezeichneten Umfang"
          f.contractualCompensation [compensationSource]], none⟩,
   ⟨"mandate-standards-correspondingly", [mandateSource], subject, .mandateRulesApply,
      .all [management, .deny (.fact "Geschäftsführung ist insoweit wirksam anders bestimmt" f.managementOtherwiseGoverned [mandateSource])], none⟩,
   ⟨"board-work-by-default-unpaid", [unpaidSource], subject, .unpaidBoard,
      .all [defined, currentlyAppointed,
        .deny (.fact "Wirksam abweichende Vergütungsregel für die Vorstandstätigkeit"
          f.remunerationOtherwiseGoverned [unpaidSource])], none⟩]


private def dated (label : String) (time : Tick) : Occurrence := ⟨label, time, .yes⟩
private def only (item : α) : Record α := ⟨some item, .yes⟩

def demoAssociation : AssociationFacts := {
  association := "Verein V", asOf := 30, qualifyingAssociation := .yes, economicBusinessPurpose := .no,
  location := { administeredIn := some ⟨"Ort A", "Land 1"⟩, differentSeatLegallyDetermined := .no },
  registration := only (dated "Eintragung" 15), registeredWithCompetentCourt := .yes,
  applicableSubsequentBGBRule := .no, relevantBylawsIdentified := .yes }

def demoDesignated : AssociationFacts := { demoAssociation with
  location := { demoAssociation.location with designatedSeat := some ⟨"Ort B", "Land 2"⟩, differentSeatLegallyDetermined := .yes } }

def demoGrant : AssociationFacts := { demoDesignated with
  economicBusinessPurpose := .yes, specialFederalRuleExists := .no,
  grant := only ⟨"Land 2", dated "Wirksame Verleihung im Sitzland" 17, .yes, demoDesignated.location⟩ }

def wrongGrant : StateGrant :=
  ⟨"Land 1", dated "Verleihung im Verwaltungsland" 17, .yes, demoDesignated.location⟩

def unknownSeatGrant : StateGrant := { wrongGrant with locationAtGrant := {} }

def demoBoard : BoardFacts := {
  association := "Verein V", asOf := 30, hasAssociation := .yes, act := dated "Geschäft G" 18, kind := .extrajudicial,
  members := ["A", "B", "C"], rosterComplete := .yes, membershipEvidence := .yes, participants := ["A", "C"],
  effectiveStatutoryOrBylawDeviation := .no, operativeRestrictionAgainstThirdParty := .no }

def demoIncoming : BoardFacts := { demoBoard with
  kind := .incoming, participants := ["A"], rosterComplete := .unknown,
  effectiveStatutoryOrBylawDeviation := .yes }

def demoOffice : OfficeFacts := {
  association := "Verein V", boardMember := "A", asOf := 30,
  membershipResolution := only (dated "Wirksamer Beschluss der Mitgliederversammlung" 13),
  appointmentOtherwiseGoverned := .no, importantReasonRestriction := .no, holdsOfficeAtAssessment := .yes,
  managesForAssociation := .yes, managementOtherwiseGoverned := .no, remunerationOtherwiseGoverned := .no }

def demoLimited : OfficeFacts := { demoOffice with
  importantReasonRestriction := .yes, grossBreachOfDuties := .no, unableToManageProperly := .no, otherImportantReason := .no }

def demoRecalled : OfficeFacts := { demoOffice with
  holdsOfficeAtAssessment := .no, effectiveRecall := only (dated "Rechtswirksamer Widerruf" 26),
  contractualCompensation := .yes }

def has (branches : List (Branch Effect)) (effect : Effect) : Bool :=
  (supportedBranches branches).any (·.outcome == effect)

def held (branches : List (Branch Effect)) (id : String) : Bool :=
  (supportedBranches branches).any (·.id == id)

def unresolved (branches : List (Branch Effect)) (id : String) : Bool :=
  branches.any fun branch => branch.id == id && !branch.supported && !branch.guard.established false

theorem nonEconomicAssociationAcquiresCapacityThroughCompetentRegistration :
    held (associationRules demoAssociation) "non-business-association-registered" = true ∧
    has (associationRules { demoAssociation with asOf := 14 }) .legalCapacity = false ∧
    has (associationRules { demoAssociation with registeredWithCompetentCourt := .no }) .legalCapacity = false ∧
    has (associationRules { demoAssociation with economicBusinessPurpose := .unknown }) .legalCapacity = false := by decide

theorem grantDependsOnEconomicPurposeAndProperState :
    let incorrectEarliestSeat := {
      wrongGrant with
      state := "Land 2"
      locationAtGrant := demoAssociation.location }
    held (associationRules demoGrant) "business-association-by-state-grant" = true ∧
    has (associationRules demoGrant) .stateGrantCompetence = true ∧
    held (associationRules demoGrant) "non-business-association-registered" = false ∧
    has (associationRules { demoGrant with grant := only wrongGrant })
      .legalCapacity = false ∧
    has (associationRules { demoGrant with specialFederalRuleExists := .yes }) .legalCapacity = false ∧
    has (associationRules { demoGrant with location := demoAssociation.location }) .legalCapacity = true ∧
    has (associationRules { demoGrant with grant := only incorrectEarliestSeat }) .legalCapacity = false := by decide

theorem designationReplacesManagementSeat :
    (supportedBranches (associationRules demoAssociation)).any (fun row => row.id == "association-seat" &&
      row.subject == "Verein V in Ort A") = true ∧
    (supportedBranches (associationRules demoDesignated)).any (fun row => row.id == "association-seat" &&
      row.subject == "Verein V in Ort B") = true ∧
    (supportedBranches (associationRules demoDesignated)).any (fun row => row.id == "association-seat" &&
      row.subject == "Verein V in Ort A") = false := by decide

theorem bylawsDependOnCapacityAndGap :
    has (associationRules demoAssociation) .bylawsGovern = true ∧
    has (associationRules { demoAssociation with applicableSubsequentBGBRule := .yes }) .bylawsGovern = false ∧
    has (associationRules { demoAssociation with applicableSubsequentBGBRule := .unknown }) .bylawsGovern = false ∧
    has (associationRules { demoAssociation with registeredWithCompetentCourt := .no }) .bylawsGovern = false := by decide

theorem boardDutyAndRepresentativePositionDiffer :
    has (boardRules { demoBoard with members := [] }) .mustHaveBoard = true ∧
    has (boardRules { demoBoard with members := [] }) .boardRepresenting = false ∧
    has (boardRules demoBoard) .boardRepresenting = true ∧
    has (boardRules { demoBoard with members := ["A"], participants := ["A"] }) .actBySoleBoard = true ∧
    has (boardRules { demoBoard with members := ["A"], participants := ["A"] }) .actByBoardMajority = false := by decide

theorem majorityAndIncomingHaveDifferentThresholds :
    has (boardRules demoBoard) .actByBoardMajority = true ∧
    has (boardRules { demoBoard with participants := ["A", "A", "D"] }) .actByBoardMajority = false ∧
    has (boardRules { demoBoard with effectiveStatutoryOrBylawDeviation := .yes }) .actByBoardMajority = false ∧
    has (boardRules demoIncoming) .addressToOneMemberSuffices = true ∧
    has (boardRules demoIncoming) .actByBoardMajority = false ∧
    has (boardRules { demoIncoming with participants := ["D"], rosterComplete := .yes })
      .addressToOneMemberSuffices = false := by decide

theorem missingSeatAndPartialBoardRemainOpen :
    unresolved (associationRules { demoGrant with grant := only unknownSeatGrant })
      "business-association-by-state-grant" = true ∧
    unresolved (boardRules { demoIncoming with participants := ["D"] }) "address-declaration-to-board-member" = true ∧
    unresolved (boardRules { demoIncoming with participants := ["D"], rosterComplete := .yes })
      "address-declaration-to-board-member" = false := by decide

theorem operativeRestrictionAppliesToParticularAct :
    let restricted := { demoBoard with operativeRestrictionAgainstThirdParty := .yes }
    has (boardRules demoBoard) .powerCanBeRestricted = true ∧
    has (boardRules restricted) .restrictionApplies = true ∧
    has (boardRules restricted) .actByBoardMajority = false ∧
    has (boardRules { restricted with matchesOperativeRestriction := .yes }) .actByBoardMajority = true ∧
    has (boardRules { restricted with matchesOperativeRestriction := .no }) .actByBoardMajority = false := by decide

theorem appointmentAndRecallAreSeparate :
    has (officeRules demoOffice) .appointed = true ∧
    has (officeRules demoOffice) .recallPermitted = true ∧
    has (officeRules demoLimited) .recallPermitted = false ∧
    has (officeRules { demoLimited with grossBreachOfDuties := .yes }) .recallPermitted = true ∧
    has (officeRules { demoLimited with unableToManageProperly := .yes }) .recallPermitted = true ∧
    has (officeRules demoRecalled) .recallPermitted = false ∧
    has (officeRules demoRecalled) .compensationPreserved = true := by decide

theorem managementDefaultsRequireNoOperativeDeviation :
    has (officeRules demoOffice) .mandateRulesApply = true ∧
    has (officeRules demoOffice) .unpaidBoard = true ∧
    has (officeRules { demoOffice with remunerationOtherwiseGoverned := .yes }) .unpaidBoard = false ∧
    has (officeRules { demoOffice with managementOtherwiseGoverned := .yes }) .mandateRulesApply = false ∧
    has (officeRules { demoOffice with appointmentOtherwiseGoverned := .yes }) .appointed = false := by decide

private def demoCase (id description : String) (branches : List (Branch Effect)) (now : Tick := 30) : PackageCase := {
  id := s!"assoc-{id}", description, findings := branches.map (Branch.map Effect.text), asOf := some now }

def package : Package := {
  id := "associations", title := "Vereinsrechtsfähigkeit, Sitz und Vorstand",
  cases := [
    demoCase "registration" "Der nichtwirtschaftliche Verein wird beim zuständigen Amtsgericht eingetragen." (associationRules demoAssociation),
    demoCase "before-registration" "Die Eintragung ist zur Bewertung noch zukünftig." (associationRules { demoAssociation with asOf := 14 }) 14,
    demoCase "court-open" "Die Zuständigkeit des eintragenden Amtsgerichts ist offen."
      (associationRules { demoAssociation with registeredWithCompetentCourt := .unknown }),
    demoCase "seat" "Wirksam bestimmter Vereinssitz in einer anderen Gemeinde als der Verwaltung." (associationRules demoDesignated),
    demoCase "grant" "Der wirtschaftliche Verein erlangt Rechtsfähigkeit durch Verleihung im Sitzland."
      (associationRules demoGrant),
    demoCase "wrong-state" "Verleihung stammt allein vom Land der Verwaltung und nicht vom Sitzland."
      (associationRules { demoGrant with grant := only wrongGrant }),
    demoCase "seat-moved" "Der Sitz befindet sich nach wirksamer Verleihung im anderen Land."
      (associationRules { demoGrant with location := demoAssociation.location }),
    demoCase "grant-seat-open" "Der Sitz am Tag der Verleihung ist ungeklärt."
      (associationRules { demoGrant with grant := only unknownSeatGrant }),
    demoCase "special-federal" "Es gibt eine bundesgesetzliche Sondervorschrift zur Rechtsfähigkeit."
      (associationRules { demoGrant with specialFederalRuleExists := .yes }),
    demoCase "law-governs" "Eine einschlägige nachfolgende Vorschrift regelt die konkrete Verfassungsfrage."
      (associationRules { demoAssociation with applicableSubsequentBGBRule := .yes }),
    demoCase "board-duty" "Bei diesem Verein ist kein amtierendes Vorstandsmitglied belegt." (boardRules { demoBoard with members := [] }),
    demoCase "board-majority" "Zwei von drei tatsächlich amtierenden Mitgliedern handeln gemeinschaftlich." (boardRules demoBoard),
    demoCase "board-single" "Einziger Vorstand, dessen Handeln für den Verein belegt ist."
      (boardRules { demoBoard with members := ["A"], participants := ["A"] }),
    demoCase "board-false-majority" "Ein Mitglied tritt zweimal auf. Die dritte mitwirkende Person gehört nicht zum Vorstand."
      (boardRules { demoBoard with participants := ["A", "A", "D"] }),
    demoCase "board-incoming" "Eine an den Verein gerichtete Erklärung wird gegenüber einem Vorstandsmitglied abgegeben."
      (boardRules demoIncoming),
    demoCase "board-incoming-stranger" "Die Erklärung wird nur gegenüber einer außenstehenden Person abgegeben."
      (boardRules { demoIncoming with participants := ["D"], rosterComplete := .yes }),
    demoCase "board-incoming-open" "Die Vorstandsliste ist unvollständig. Die Mitgliedschaft der empfangenden Person ist ungeklärt."
      (boardRules { demoIncoming with participants := ["D"] }),
    demoCase "board-restriction" "Die gegenüber dem Dritten wirksame Beschränkung erfasst die konkrete Handlung."
      (boardRules { demoBoard with operativeRestrictionAgainstThirdParty := .yes, matchesOperativeRestriction := .no }),
    demoCase "appointment" "Bestellung durch die Mitgliederversammlung und Geschäftsführung ohne Sonderregel." (officeRules demoOffice),
    demoCase "without-important-reason" "Satzungsgrenze auf wichtigen Grund. Ein solcher ist ausdrücklich ausgeschlossen." (officeRules demoLimited),
    demoCase "with-important-reason" "Satzungsgrenze auf wichtigen Grund. Grobe Pflichtverletzung als Grund belegt."
      (officeRules { demoLimited with grossBreachOfDuties := .yes }),
    demoCase "unable-to-manage" "Unfähigkeit zur ordnungsmäßigen Geschäftsführung als wichtiger Grund belegt."
      (officeRules { demoLimited with unableToManageProperly := .yes }),
    demoCase "compensation" "Nach wirksamem Widerruf bleibt ein gesondert begründeter Vergütungsanspruch des bisherigen Vorstands bestehen."
      (officeRules demoRecalled),
    demoCase "paid-work" "Eine wirksame Vergütungsregel für das amtierende Vorstandsmitglied gilt."
      (officeRules { demoOffice with remunerationOtherwiseGoverned := .yes })] }

end GermanLegalLean.BGB.Associations
