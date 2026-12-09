import GermanLegalLean.Statutes.BGB.AssociationDecisions

namespace GermanLegalLean.BGB.AssociationDissolution

open AssociationDecisions (Resolution)
open PerformanceBreach (Occurrence Record)

abbrev dissolveSource := "bgb.41.1.dissolution-resolution"
abbrev quorumSource := "bgb.41.2.dissolution-majority"
abbrev insolvencyDissolveSource := "bgb.42.1.1.insolvency-dissolution"
abbrev insolvencyDenialSource := "bgb.42.1.1.final-denial-dissolution"
abbrev resumeSource := "bgb.42.1.2.continuation-after-insolvency"
abbrev withoutPersonalitySource := "bgb.42.1.3.continuation-without-capacity"
abbrev recoverPersonalitySource := "bgb.42.1.3.continuation-with-capacity"
abbrev petitionDutySource := "bgb.42.2.1.insolvency-petition-duty"
abbrev creditorLossSource := "bgb.42.2.2.liability-for-delayed-petition"
abbrev jointDebtSource := "bgb.42.2.2.joint-liability-for-delay"
abbrev withdrawalSource := "bgb.43.1.withdrawal-of-granted-capacity"
abbrev seatLawSource := "bgb.44.1.state-law-for-withdrawal"
abbrev directSource := "bgb.45.1.1.charter-designation"
abbrev organSource := "bgb.45.2.1.organ-designation-power"
abbrev publicSource := "bgb.45.2.2.public-body-designation"
abbrev memberSource := "bgb.45.3.1.equal-member-shares"
abbrev fiscusSource := "bgb.45.3.1.state-fiscus"
abbrev successionSource := "bgb.46.1.fiscus-succession-analogy"
abbrev purposeUseSource := "bgb.46.2.fiscus-purpose-use"
abbrev liquidationSource := "bgb.47.1.liquidation-unless-insolvency"

inductive AssemblyProcedure where
  | statutory
  | otherEffective (fulfilled : Evidence)
  deriving Repr

structure AssemblyDecision where
  resolution : Resolution
  concernsAssociationAndMeasure : Evidence := .unknown
  procedure : AssemblyProcedure := .statutory
  deriving Repr

def AssemblyDecision.unanimousText (f : AssemblyDecision) : Guard := .all [
  AssociationDecisions.assemblyDefault "§ 32 Absatz 3 gilt für diesen Beschluss"
    f.resolution.contraryAssemblyProcedure, f.resolution.allText]

def AssemblyDecision.meetingProcedure (f : AssemblyDecision) : Guard := .all [
  f.resolution.modePermitted, f.resolution.noticeIncludesSubject,
  AssociationDecisions.assemblyDefault "Satzung verdrängt die Pflicht zur Gegenstandsangabe"
    f.resolution.contraryAssemblyNotice]

def AssemblyDecision.procedureEstablished (f : AssemblyDecision) : Guard :=
  match f.procedure with
  | .statutory =>
    if f.resolution.mode == .outsideMeeting then f.unanimousText else f.meetingProcedure
  | .otherEffective fulfilled =>
    .fact "Wirksam abweichende Satzungsregel zum Beschlussverfahren ist erfüllt" fulfilled
      [AssociationDecisions.deviationSource]

def AssemblyDecision.belongs (f : AssemblyDecision) (atTime : Tick) (sources : List String) : Guard := .all [
  f.resolution.occurred, .check "Beschluss liegt bis zum Bewertungszeitpunkt vor"
    (f.resolution.decision.atTime ≤ atTime), f.resolution.memberScope, f.resolution.competent,
  .fact "Dieser Beschluss der Mitgliederversammlung betrifft den genannten Verein und genau diese Maßnahme"
    f.concernsAssociationAndMeasure sources, f.procedureEstablished]

inductive DissolutionMajority where
  | statutory
  | charter (effective : Evidence) (fulfilled : Evidence)
  | unknown
  deriving Repr

structure DissolutionResolution where
  association : String
  decision : AssemblyDecision
  majority : DissolutionMajority := .unknown
  deriving Repr

def DissolutionResolution.requiredMajority (f : DissolutionResolution) : Guard :=
  match f.majority with
  | .statutory =>
    match f.decision.resolution.mode, f.decision.procedure with
    | .outsideMeeting, .statutory => f.decision.unanimousText
    | _, _ => f.decision.resolution.threeQuarters
  | .charter effective fulfilled => .all [
      .fact "Satzung regelt die Mehrheit zur Vereinsauflösung wirksam abweichend" effective [quorumSource],
      .fact "Abweichende Mehrheit für diesen Auflösungsbeschluss erreicht" fulfilled [quorumSource]]
  | .unknown => .fact "Maßgebliches Mehrheitserfordernis zur Auflösung geklärt" .unknown [quorumSource]

def voluntaryDissolutionRules (f : DissolutionResolution) : List (Branch String) :=
  let time := f.decision.resolution.decision.atTime
  let requirements := Guard.all [
    .check "Verein identifiziert" (!f.association.isEmpty),
    f.decision.belongs f.decision.resolution.asOf [dissolveSource], f.requiredMajority]
  [⟨"assembly-dissolves-association", [dissolveSource, quorumSource], f.association,
    "Der wirksame Beschluss der Mitgliederversammlung löst den Verein im geprüften Ausschnitt auf.",
    requirements, some time⟩]

inductive InsolvencyExit where
  | atDebtorRequest (termination : Occurrence)
  | afterContinuationPlan (termination : Occurrence) (planConfirmation : Record Occurrence)
      (providesContinuation : Evidence)
  | other (termination : Occurrence)
  deriving Repr

def InsolvencyExit.exitsAt : InsolvencyExit → Tick
  | .atDebtorRequest event | .afterContinuationPlan event _ _ | .other event => event.atTime

def InsolvencyExit.qualifies (exit : InsolvencyExit) (openedAt asOf : Tick) : Guard :=
  let timeline := Guard.check "Die Beendigung liegt zwischen Eröffnung und Bewertung"
    (openedAt ≤ exit.exitsAt && exit.exitsAt ≤ asOf)
  match exit with
  | .atDebtorRequest order => .all [timeline,
      order.observed asOf "Einstellung auf Antrag des Schuldners" [resumeSource]]
  | .afterContinuationPlan order confirmation provides => .all [timeline,
      order.observed asOf "Aufhebung des Verfahrens nach Insolvenzplan" [resumeSource],
      .fact "Bestätigter Insolvenzplan sieht Fortbestand dieses Vereins vor" provides [resumeSource],
      confirmation.guard "Bestätigung des maßgeblichen Insolvenzplans" [resumeSource] fun plan => .all [
        plan.observed order.atTime "Bestätigung des Insolvenzplans" [resumeSource],
        .check "Die Bestätigung liegt zwischen Eröffnung und Aufhebung" (openedAt ≤ plan.atTime)]]
  | .other _ => .check "Beendigung ist einer der in § 42 Absatz 1 Satz 2 genannten Fälle" false

structure AssociationInsolvency where
  association : String
  asOf : Tick
  opening : Record Occurrence := {}
  finalDenialForLackOfEstate : Record Occurrence := {}
  charterContinuationWithoutCapacity : Evidence := .unknown
  termination : Record InsolvencyExit := {}
  continuationResolution : Option AssemblyDecision := none
  continuationMajorityMet : Evidence := .unknown
  deriving Repr

def insolvencyRules (f : AssociationInsolvency) : List (Branch String) :=
  let subject := f.association
  let scope := Guard.check "Verein zu diesem Insolvenzverfahren identifiziert" (!subject.isEmpty)
  let opening := f.opening.guard "Eröffnung dieses Insolvenzverfahrens" [insolvencyDissolveSource]
    (·.observed f.asOf "Eröffnungsbeschluss" [insolvencyDissolveSource])
  let denial := f.finalDenialForLackOfEstate.guard "Rechtskraft der Abweisung mangels Masse" [insolvencyDenialSource]
    (·.observed f.asOf "Rechtskräftige Abweisung mangels Masse" [insolvencyDenialSource])
  let dispositionConsistent := Guard.fact "Kein Widerspruch zwischen den festgestellten Eröffnungs- und Abweisungsbefunden"
    (if opening.established && denial.established then .disputed else .yes) [insolvencyDissolveSource]
  let charter := Guard.fact "Wirksame Satzungsregel zum Fortbestand als nicht rechtsfähiger Verein bei Eröffnung"
    f.charterContinuationWithoutCapacity [withoutPersonalitySource]
  let eligible (asOf : Tick) := f.opening.guard "Eröffnung des beendeten Insolvenzverfahrens"
    [insolvencyDissolveSource] fun order => .all [order.observed asOf "Eröffnung" [insolvencyDissolveSource],
      f.termination.guard "Qualifizierte Beendigung desselben Insolvenzverfahrens" [resumeSource]
        (·.qualifies order.atTime asOf)]
  let continuation := match f.continuationResolution with
    | none => Guard.fact "Fortsetzungsbeschluss ist festgestellt" .unknown [resumeSource]
    | some decision => .all [decision.belongs f.asOf [resumeSource],
        eligible decision.resolution.decision.atTime,
        .fact "Die für den Fortsetzungsbeschluss maßgebliche Mehrheit ist erreicht"
          f.continuationMajorityMet [resumeSource]]
  let canResume := Guard.all [scope, dispositionConsistent, eligible f.asOf]
  [⟨"opening-dissolves-association", [insolvencyDissolveSource, withoutPersonalitySource], subject,
    "Die Eröffnung löst den Verein auf. Die bezeichnete Fortsetzungsregel greift in diesem Fall nicht.",
    .all [scope, dispositionConsistent, opening, .deny charter], f.opening.selected.map (·.atTime)⟩,
   ⟨"final-denial-dissolves-association", [insolvencyDenialSource], subject,
    "Die Abweisung mangels Masse löst den Verein mit Rechtskraft auf.",
    .all [scope, dispositionConsistent, denial], f.finalDenialForLackOfEstate.selected.map (·.atTime)⟩,
   ⟨"association-continues-without-capacity", [withoutPersonalitySource, insolvencyDissolveSource], subject,
    "Der Verein besteht ab Eröffnung nach seiner Satzung als nicht rechtsfähiger Verein fort.",
    .all [scope, dispositionConsistent, opening, charter], f.opening.selected.map (·.atTime)⟩,
   ⟨"assembly-may-resume-association", [resumeSource], subject,
    "Die Art der Beendigung eröffnet der Mitgliederversammlung die Befugnis zur Fortsetzung.",
    canResume, f.termination.selected.map InsolvencyExit.exitsAt⟩,
   ⟨"resumption-resolution-effective", [resumeSource], subject,
    "Der Verein ist im bezeichneten Umfang durch Beschluss der Mitgliederversammlung fortgesetzt.",
    .all [canResume, continuation, .deny charter], f.continuationResolution.map (·.resolution.decision.atTime)⟩,
   ⟨"resumed-association-has-capacity", [recoverPersonalitySource, resumeSource], subject,
    "Der satzungsgemäß ohne Rechtsfähigkeit fortbestehende Verein wird durch Beschluss als rechtsfähiger Verein fortgesetzt.",
    .all [canResume, continuation, charter], f.continuationResolution.map (·.resolution.decision.atTime)⟩]

structure InsolvencyBoardDuty where
  association : String
  boardMember : String
  creditor : String
  asOf : Tick
  conditionAssessment : Occurrence
  unableToPay : Evidence := .unknown
  overIndebted : Evidence := .unknown
  boardMembershipAtDelay : Evidence := .unknown
  applicationDelayed : Evidence := .unknown
  delayedAt : Option Tick := none
  personalFault : Evidence := .unknown
  creditorLoss : Record Occurrence := {}
  causedByDelay : Evidence := .unknown
  deriving Repr

def boardDutyRules (f : InsolvencyBoardDuty) : List (Branch String) :=
  let trigger := Guard.all [.check "Verein identifiziert" (!f.association.isEmpty),
    f.conditionAssessment.observed f.asOf "Maßgeblicher Vermögenszustand" [petitionDutySource], .any [
      .fact "Zahlungsunfähigkeit ist für diesen Zeitpunkt rechtlich festgestellt" f.unableToPay [petitionDutySource],
      .fact "Überschuldung ist für diesen Zeitpunkt rechtlich festgestellt" f.overIndebted [petitionDutySource]]]
  let delay := Guard.all [.fact "Der gebotene Antrag wurde verzögert" f.applicationDelayed [creditorLossSource],
    match f.delayedAt with
    | some time => .check "Verzögerung zwischen Zahlungskrise und Bewertung"
        (f.conditionAssessment.atTime ≤ time && time ≤ f.asOf)
    | none => .fact "Rechtlich erheblicher Verzögerungszeitpunkt festgestellt" .unknown [creditorLossSource]]
  [⟨"board-must-petition-insolvency", [petitionDutySource], f.association,
    "Der Vorstand muss die Eröffnung des Insolvenzverfahrens beantragen.", trigger, some f.conditionAssessment.atTime⟩,
   ⟨"board-member-jointly-liable-for-delay", [creditorLossSource, jointDebtSource, petitionDutySource], f.boardMember,
    "Das bezeichnete Vorstandsmitglied haftet dem Gläubiger für seinen Verzögerungsschaden als Gesamtschuldner.",
    .all [trigger, delay, .check "Vorstandsmitglied und Gläubiger identifiziert"
        (!f.boardMember.isEmpty && !f.creditor.isEmpty),
      .fact "Zu diesem Zeitpunkt Vorstandsmitglied" f.boardMembershipAtDelay [creditorLossSource],
      .fact "Dem konkreten Vorstandsmitglied fällt Verschulden zur Last" f.personalFault [creditorLossSource],
      f.creditorLoss.guard "Schaden des konkreten Gläubigers" [creditorLossSource] fun loss => .all [
        loss.observed f.asOf "Gläubigerschaden" [creditorLossSource],
        .check "Gläubigerschaden ab dem Verzögerungszeitpunkt" (f.delayedAt.all (· ≤ loss.atTime))],
      .fact "Der bezeichnete Schaden ist durch die Verzögerung verursacht" f.causedByDelay [creditorLossSource]],
    f.creditorLoss.selected.map (·.atTime)⟩]

inductive State where
  | badenWuerttemberg | bavaria | berlin | brandenburg | bremen | hamburg | hesse | lowerSaxony
  | mecklenburgWesternPomerania | northRhineWestphalia | rhinelandPalatinate | saarland
  | saxony | saxonyAnhalt | schleswigHolstein | thuringia
  deriving BEq, Repr

def State.label : State → String
  | .badenWuerttemberg => "Baden-Württemberg"
  | .bavaria => "Bayern"
  | .berlin => "Berlin"
  | .brandenburg => "Brandenburg"
  | .bremen => "Bremen"
  | .hamburg => "Hamburg"
  | .hesse => "Hessen"
  | .lowerSaxony => "Niedersachsen"
  | .mecklenburgWesternPomerania => "Mecklenburg-Vorpommern"
  | .northRhineWestphalia => "Nordrhein-Westfalen"
  | .rhinelandPalatinate => "Rheinland-Pfalz"
  | .saarland => "Saarland"
  | .saxony => "Sachsen"
  | .saxonyAnhalt => "Sachsen-Anhalt"
  | .schleswigHolstein => "Schleswig-Holstein"
  | .thuringia => "Thüringen"

def seatIn (state : Option State) (sources : List String) : Guard :=
  match state with
  | some land => .fact s!"Vereinssitz liegt zum maßgeblichen Zeitpunkt in {land.label}" .yes sources
  | none => .fact "Maßgebliches Sitzland festgestellt" .unknown sources

structure CapacityWithdrawal where
  association : String
  asOf : Tick
  grantedCapacity : Evidence := .unknown
  differentPurposePursued : Evidence := .unknown
  seatState : Option State := none
  decision : Record Occurrence := {}
  deriving Repr

def withdrawalRules (f : CapacityWithdrawal) : List (Branch String) :=
  let scope := Guard.all [.check "Verein identifiziert" (!f.association.isEmpty),
    .fact "Rechtsfähigkeit beruht auf staatlicher Verleihung" f.grantedCapacity [withdrawalSource]]
  let canWithdraw := Guard.all [scope,
    .fact "Verein verfolgt einen anderen als seinen Satzungszweck" f.differentPurposePursued [withdrawalSource]]
  let state := (f.seatState.map State.label).getD "offen"
  [⟨"granted-capacity-may-be-withdrawn", [withdrawalSource], f.association,
    "Die Rechtsfähigkeit kann dem Verein aufgrund seiner Zweckverfolgung entzogen werden.", canWithdraw, none⟩,
   ⟨"state-law-controls-capacity-withdrawal", [seatLawSource, withdrawalSource], f.association,
    s!"Für Zuständigkeit und Verfahren der Entziehung nach § 43 gilt das Recht des Sitzlandes {state}.",
    .all [scope, seatIn f.seatState [seatLawSource]], none⟩,
   ⟨"capacity-is-withdrawn", [withdrawalSource, seatLawSource], f.association,
    "Die Rechtsfähigkeit ist durch die rechtlich festgestellte Entziehungsentscheidung entzogen.",
    .all [canWithdraw, seatIn f.seatState [seatLawSource],
      f.decision.guard "Nach einschlägigem Landesrecht wirksame Entziehungsentscheidung" [seatLawSource]
        (·.observed f.asOf "Wirksame Entziehung" [withdrawalSource])], f.decision.selected.map (·.atTime)⟩]

inductive EndKind where
  | dissolution | capacityWithdrawal
  deriving Repr

inductive Beneficiary where
  | person (id : String)
  | publicFoundation (id : String)
  | publicInstitution (id : String)
  | fiscus (state : State)
  deriving BEq, Repr

def Beneficiary.label : Beneficiary → String
  | .person id | .publicFoundation id | .publicInstitution id => id
  | .fiscus land => "Landesfiskus " ++ land.label

def Beneficiary.publicBody : Beneficiary → Bool
  | .publicFoundation _ | .publicInstitution _ => true
  | .person _ | .fiscus _ => false

def Beneficiary.isFiscus : Beneficiary → Bool
  | .fiscus _ => true
  | _ => false

inductive NominationMethod where
  | charter | charterOrgan | publicAssembly
  deriving BEq, Repr

structure Nomination where
  method : NominationMethod
  persons : List Beneficiary
  individualAct : Occurrence
  otherwiseEffectiveForThisAnfall : Evidence := .unknown
  issuedByCompetentOrgan : Evidence := .unknown
  deriving Repr

structure AssetCase where
  association : String
  asOf : Tick
  endKind : EndKind
  ending : Occurrence
  nomination : Record Nomination := {}
  charterAuthorizesOrgan : Evidence := .unknown
  hasEconomicPurpose : Evidence := .unknown
  exclusivelyServedMembers : Evidence := .unknown
  membersAtEnding : List String := []
  membershipListComplete : Evidence := .unknown
  seatStateAtEnding : Option State := none
  insolvencyOpenedOverAssets : Evidence := .unknown
  suitablePurposeUsePossible : Evidence := .unknown
  deriving Repr

def AssetCase.scope (f : AssetCase) : Guard :=
  let event := match f.endKind with
    | .dissolution => "Vereinsauflösung"
    | .capacityWithdrawal => "Entziehung der Rechtsfähigkeit"
  .all [.check "Verein identifiziert" (!f.association.isEmpty), f.ending.observed f.asOf event [directSource]]

def AssetCase.byOrgan (f : AssetCase) : Guard :=
  .fact "Satzung überträgt die Bestimmung dem bezeichneten Organ" f.charterAuthorizesOrgan [organSource]

def AssetCase.publicRoute (f : AssetCase) : Guard :=
  .deny (.fact "Satzungszweck ist auf einen wirtschaftlichen Geschäftsbetrieb gerichtet" f.hasEconomicPurpose [publicSource])

def AssetCase.nominationGuard (f : AssetCase) (method : NominationMethod) : Guard :=
  f.nomination.guard "Für diesen Vermögensanfall maßgebliche Bestimmung" [directSource] fun n => .all [
    .check "Bestimmungsweg entspricht dieser Alternative" (n.method == method),
    n.individualAct.observed (if method == .charter then min f.ending.atTime f.asOf else f.asOf)
      "Maßgeblicher Bestimmungsakt" [directSource],
    .fact "Bestimmungsakt betrifft diesen Anfall und ist im Übrigen wirksam" n.otherwiseEffectiveForThisAnfall [directSource],
    .check "Anfallberechtigte sind eindeutig bezeichnet" (!n.persons.isEmpty && n.persons.all (!·.label.isEmpty)),
    match method with
    | .charter => .top
    | .charterOrgan => .all [f.byOrgan,
        .fact "Die Mitgliederversammlung oder das bezeichnete andere Organ hat wirksam beschlossen"
          n.issuedByCompetentOrgan [organSource]]
    | .publicAssembly => .all [f.publicRoute,
        .fact "Die Mitgliederversammlung hat wirksam beschlossen" n.issuedByCompetentOrgan [publicSource],
        .check "Bestimmt sind ausschließlich öffentliche Stiftungen oder Anstalten"
          (n.persons.all Beneficiary.publicBody)]]

def AssetCase.completeMembers (f : AssetCase) : Guard :=
  let unique := f.membersAtEnding.eraseDups.length == f.membersAtEnding.length
  .all [.fact "Vollständiger Mitgliederbestand zum Auflösungs- oder Entziehungszeitpunkt"
    (if f.membershipListComplete == .no then .unknown else f.membershipListComplete) [memberSource],
    .fact "Zum Ereigniszeitpunkt sind Mitglieder eindeutig erfasst"
      (if !unique then .disputed else if f.membersAtEnding.isEmpty then .unknown
        else if f.membersAtEnding.all (!·.isEmpty) then .yes else .disputed) [memberSource]]

def assetRules (f : AssetCase) : List (Branch String) :=
  let s := f.association
  let scope := f.scope
  let direct := f.nominationGuard .charter
  let viaOrgan := f.nominationGuard .charterOrgan
  let publicBody := f.nominationGuard .publicAssembly
  let anyDesignation := Guard.any [direct, viaOrgan, publicBody]
  let memberPurpose := Guard.fact "Der Verein diente laut Satzung ausschließlich den Interessen seiner Mitglieder"
    f.exclusivelyServedMembers [memberSource]
  let members := Guard.all [scope, .deny anyDesignation, memberPurpose, f.completeMembers]
  let seatFiscus := Guard.all [scope, .deny anyDesignation, .deny memberPurpose, seatIn f.seatStateAtEnding [fiscusSource]]
  let persons := ((f.nomination.selected.map (·.persons)).getD []).map Beneficiary.label
  let namedFiscus := match f.nomination.selected with
    | none => Guard.bottom
    | some n => .all [anyDesignation, .check "Bestimmung zugunsten des Fiskus" (n.persons.any Beneficiary.isFiscus)]
  let namedNonFiscus := match f.nomination.selected with
    | none => Guard.bottom
    | some n => .all [anyDesignation, .check "Bestimmung nur zugunsten anderer Anfallberechtigter"
        (!n.persons.any Beneficiary.isFiscus)]
  let fiscus := Guard.any [seatFiscus, .all [scope, namedFiscus]]
  let nonFiscus := Guard.any [members, .all [scope, namedNonFiscus]]
  let event := some f.ending.atTime
  [⟨"charter-designates-beneficiaries", [directSource], s,
    s!"Das Vermögen fällt an die satzungsmäßig bestimmten Personen {String.intercalate ", " persons}.",
    .all [scope, direct], event⟩,
   ⟨"charter-may-authorize-organ-designation", [organSource], s,
    "Die Satzung kann die Bestimmung der Anfallberechtigten der Mitgliederversammlung oder einem Vereinsorgan übertragen.",
    .check "Verein identifiziert" (!s.isEmpty), none⟩,
   ⟨"organ-designates-beneficiaries", [organSource], s,
    s!"Die wirksame Bestimmung durch das zuständige Organ trägt den Anfall an {String.intercalate ", " persons}.",
    .all [scope, viaOrgan], event⟩,
   ⟨"assembly-may-designate-public-body", [publicSource], s,
    "Die Mitgliederversammlung darf das Vermögen einer öffentlichen Stiftung oder Anstalt zuweisen.",
    .all [.check "Verein identifiziert" (!s.isEmpty), f.publicRoute], none⟩,
   ⟨"assembly-designates-public-body", [publicSource], s,
    s!"Der wirksame Versammlungsbeschluss trägt den Anfall an {String.intercalate ", " persons}.",
    .all [scope, publicBody], event⟩,
   ⟨"members-acquire-equal-shares", [memberSource], s,
    s!"Die Mitglieder beim Auflösungs- oder Entziehungsereignis erhalten je 1/{f.membersAtEnding.length} des Anfalls. Betroffen sind {String.intercalate ", " f.membersAtEnding}.",
    members, event⟩,
   ⟨"assets-fall-to-seat-fiscus", [fiscusSource], s,
    s!"Der Landesfiskus am maßgeblichen Vereinssitz ({(f.seatStateAtEnding.map State.label).getD "offen"}) ist Anfallberechtigter.",
    seatFiscus, event⟩,
   ⟨"fiscus-succession-rules-apply", [successionSource], s,
    "Die Vorschriften über den gesetzlichen Erbanfall an den Fiskus sind entsprechend anzuwenden.", fiscus, none⟩,
   ⟨"fiscus-must-use-assets-for-purpose-if-possible", [purposeUseSource], s,
    "Der Fiskus muss das Vermögen soweit tunlich zweckentsprechend verwenden.", fiscus, none⟩,
   ⟨"fiscus-purpose-use-is-feasible", [purposeUseSource], s,
    "Die bezeichnete zweckentsprechende Verwendung ist nach der Fallakte tunlich.", .all [fiscus,
      .fact "Konkret zweckentsprechende Verwendung ist tunlich" f.suitablePurposeUsePossible [purposeUseSource]], none⟩,
   ⟨"liquidation-required", [liquidationSource], s,
    "Das Vermögen ist zu liquidieren. Der Anfall an andere Berechtigte und der fehlende Insolvenzvorrang sind belegt.",
    .all [nonFiscus, .deny (.fact "Derselbe Vermögensanfall ist einem einschlägig eröffneten Insolvenzverfahren zugeordnet"
      f.insolvencyOpenedOverAssets [liquidationSource])], none⟩]

private def actual (event : String) (time : Tick) : Occurrence := ⟨event, time, .yes⟩

private def only (event : α) : Record α := ⟨some event, .yes⟩

private def noneRecorded : Record α := ⟨none, .yes⟩

private def vote (id : String) (value : AssociationDecisions.Vote) : AssociationDecisions.Voter := {
  id, vote := value, belongsToBody := .yes, transactionWithVoter := .no, litigationWithVoter := .no }

private def majorityDecision : AssemblyDecision := {
  concernsAssociationAndMeasure := .yes,
  resolution := {
    subject := "Auflösung des Vereins V", asOf := 50, body := .members, mode := .inPerson,
    decision := actual "Auflösungsbeschluss" 20, matterInBodyCompetence := .yes,
    notice := only (actual "Berufung mit Antrag zur Auflösung" 12), subjectInNotice := .yes,
    votesComplete := .yes, contraryAssemblyNotice := .no,
    voters := [vote "Ada" .yes, vote "Ben" .yes, vote "Clara" .yes, vote "Duru" .no, vote "Emi" .abstention] } }

private def dissolution : DissolutionResolution := {
  association := "Verein V", decision := majorityDecision, majority := .statutory }

private def simpleMajority : DissolutionResolution := { dissolution with
  decision := { majorityDecision with
    resolution := { majorityDecision.resolution with voters := [vote "Ada" .yes, vote "Ben" .yes, vote "Duru" .no] } } }

private def separateBallotProcedure : DissolutionResolution := { dissolution with
  decision := { majorityDecision with
    procedure := .otherEffective .yes,
    resolution := { majorityDecision.resolution with
      mode := .outsideMeeting, contraryAssemblyProcedure := .yes } } }

private def continuation (date : Tick) : AssemblyDecision := { majorityDecision with
  resolution := { majorityDecision.resolution with
    subject := "Fortsetzung des Vereins V", decision := actual "Fortsetzungsbeschluss" date,
    notice := only (actual "Berufung mit Antrag zur Fortsetzung" 15) } }

private def proceeding : AssociationInsolvency := {
  association := "Verein V", asOf := 50, opening := only (actual "Eröffnungsbeschluss" 16),
  finalDenialForLackOfEstate := noneRecorded, charterContinuationWithoutCapacity := .no,
  termination := only (.atDebtorRequest (actual "Einstellung auf Antrag des Vereins" 35)),
  continuationResolution := some (continuation 39), continuationMajorityMet := .yes }

private def refusal : AssociationInsolvency := { proceeding with
  opening := noneRecorded, finalDenialForLackOfEstate := only (actual "Rechtskraft der Abweisung" 24),
  termination := noneRecorded, continuationResolution := none }

private def planResumed : AssociationInsolvency := { proceeding with
  charterContinuationWithoutCapacity := .yes,
  termination := only (.afterContinuationPlan (actual "Aufhebung nach Insolvenzplan" 35)
    (only (actual "Rechtskräftige Planbestätigung" 31)) .yes) }

private def boardDuty : InsolvencyBoardDuty := {
  association := "Verein V", asOf := 50, boardMember := "Ada", creditor := "Gläubiger G",
  conditionAssessment := actual "Beurteilte Zahlungsfähigkeit am Stichtag" 12,
  unableToPay := .yes, overIndebted := .no, boardMembershipAtDelay := .yes, applicationDelayed := .yes,
  delayedAt := some 18, personalFault := .yes, creditorLoss := only (actual "Schaden des G" 28),
  causedByDelay := .yes }

private def withdrawal : CapacityWithdrawal := {
  association := "Verein V", asOf := 50, grantedCapacity := .yes, differentPurposePursued := .yes,
  seatState := some .saxony, decision := only (actual "Wirksame Entziehungsentscheidung" 24) }

private def assets : AssetCase := {
  association := "Verein V", asOf := 50, endKind := .dissolution, ending := actual "Auflösung" 20,
  nomination := noneRecorded, charterAuthorizesOrgan := .no, hasEconomicPurpose := .no,
  exclusivelyServedMembers := .yes, membersAtEnding := ["Ada", "Ben", "Clara"], membershipListComplete := .yes,
  seatStateAtEnding := some .saxony, insolvencyOpenedOverAssets := .no }

private def fiscusAssets : AssetCase := { assets with
  endKind := .capacityWithdrawal, ending := actual "Entziehung der Rechtsfähigkeit" 24,
  exclusivelyServedMembers := .no, suitablePurposeUsePossible := .yes }

private def designate (method : NominationMethod) (persons : List Beneficiary) : Record Nomination :=
  only {
    method, persons, individualAct := actual "Anfallbestimmung" 15, otherwiseEffectiveForThisAnfall := .yes,
    issuedByCompetentOrgan := .yes }

private def lateCharterNomination : Record Nomination := only {
  method := .charter, persons := [.person "Stiftung F"],
  individualAct := actual "Neue Satzungsbestimmung nach der Auflösung" 25,
  otherwiseEffectiveForThisAnfall := .yes }

private def result (findings : List (Branch String)) (id : String) : Option Evidence :=
  (findings.find? fun b => b.id == id).map fun branch =>
    if branch.supported then .yes else if branch.guard.established false then .no else .unknown

private def effectTime (findings : List (Branch String)) (id : String) : Option Tick :=
  (findings.find? fun b => b.id == id && b.supported).bind (·.eventAt)

theorem dissolutionUsesQualifiedOrEffectiveCharterMajority :
    result (voluntaryDissolutionRules dissolution) "assembly-dissolves-association" = some .yes ∧
    result (voluntaryDissolutionRules simpleMajority) "assembly-dissolves-association" = some .no ∧
    result (voluntaryDissolutionRules { simpleMajority with majority := .charter .yes .yes })
      "assembly-dissolves-association" = some .yes ∧
    result (voluntaryDissolutionRules { simpleMajority with majority := .charter .unknown .yes })
      "assembly-dissolves-association" = some .unknown ∧
    result (voluntaryDissolutionRules separateBallotProcedure) "assembly-dissolves-association" = some .yes := by decide

theorem insolvencyDissolutionUsesOpeningOrFinalDenial :
    effectTime (insolvencyRules proceeding) "opening-dissolves-association" = some 16 ∧
    effectTime (insolvencyRules refusal) "final-denial-dissolves-association" = some 24 ∧
    result (insolvencyRules { refusal with asOf := 23 }) "final-denial-dissolves-association" = some .no ∧
    result (insolvencyRules { proceeding with finalDenialForLackOfEstate := refusal.finalDenialForLackOfEstate })
      "opening-dissolves-association" = some .unknown ∧
    result (insolvencyRules planResumed) "opening-dissolves-association" = some .no := by decide

theorem continuationNeedsEligibleTerminationAndLaterResolution :
    effectTime (insolvencyRules proceeding) "assembly-may-resume-association" = some 35 ∧
    effectTime (insolvencyRules proceeding) "resumption-resolution-effective" = some 39 ∧
    result (insolvencyRules { proceeding with continuationResolution := some (continuation 30) })
      "resumption-resolution-effective" = some .no ∧
    result (insolvencyRules { proceeding with termination := only (.other (actual "Andere Einstellung" 35)) })
      "assembly-may-resume-association" = some .no ∧
    result (insolvencyRules refusal) "resumption-resolution-effective" = some .no ∧
    effectTime (insolvencyRules planResumed) "association-continues-without-capacity" = some 16 ∧
    effectTime (insolvencyRules planResumed) "resumed-association-has-capacity" = some 39 ∧
    result (insolvencyRules { planResumed with continuationResolution := none })
      "resumed-association-has-capacity" = some .unknown := by decide

theorem insolvencyPetitionDutyAndDelayLiabilityAreDistinct :
    result (boardDutyRules boardDuty) "board-must-petition-insolvency" = some .yes ∧
    result (boardDutyRules { boardDuty with unableToPay := .no, overIndebted := .yes })
      "board-must-petition-insolvency" = some .yes ∧
    result (boardDutyRules { boardDuty with applicationDelayed := .no }) "board-must-petition-insolvency" = some .yes ∧
    result (boardDutyRules { boardDuty with applicationDelayed := .no })
      "board-member-jointly-liable-for-delay" = some .no ∧
    effectTime (boardDutyRules boardDuty) "board-member-jointly-liable-for-delay" = some 28 ∧
    result (boardDutyRules { boardDuty with personalFault := .no }) "board-member-jointly-liable-for-delay" = some .no ∧
    result (boardDutyRules { boardDuty with causedByDelay := .unknown })
      "board-member-jointly-liable-for-delay" = some .unknown := by decide

theorem withdrawalNeedsGrantAndPurposeAndChoiceOfStateLaw :
    result (withdrawalRules withdrawal) "granted-capacity-may-be-withdrawn" = some .yes ∧
    effectTime (withdrawalRules withdrawal) "capacity-is-withdrawn" = some 24 ∧
    result (withdrawalRules { withdrawal with grantedCapacity := .no }) "granted-capacity-may-be-withdrawn" = some .no ∧
    result (withdrawalRules { withdrawal with differentPurposePursued := .no })
      "granted-capacity-may-be-withdrawn" = some .no ∧
    result (withdrawalRules { withdrawal with seatState := none }) "state-law-controls-capacity-withdrawal" = some .unknown ∧
    result (withdrawalRules { withdrawal with decision := noneRecorded }) "capacity-is-withdrawn" = some .no := by decide

theorem assetDesignationTakesPrecedenceOverFallback :
    result (assetRules { assets with nomination := designate .charter [.person "Stiftung F"] })
      "charter-designates-beneficiaries" = some .yes ∧
    result (assetRules { assets with nomination := designate .charter [.person "Stiftung F"] })
      "members-acquire-equal-shares" = some .no ∧
    result (assetRules { assets with nomination := lateCharterNomination }) "charter-designates-beneficiaries" = some .no ∧
    result (assetRules { assets with nomination := lateCharterNomination }) "members-acquire-equal-shares" = some .yes ∧
    result (assetRules { assets with nomination := designate .charterOrgan [.person "A"], charterAuthorizesOrgan := .yes })
      "organ-designates-beneficiaries" = some .yes ∧
    result (assetRules { assets with nomination := designate .charterOrgan [.person "A"] })
      "organ-designates-beneficiaries" = some .no ∧
    result (assetRules { assets with nomination := designate .publicAssembly [.publicInstitution "Anstalt A"] })
      "assembly-designates-public-body" = some .yes ∧
    result (assetRules { assets with nomination := designate .publicAssembly [.person "A"] })
      "assembly-designates-public-body" = some .no ∧
    result (assetRules { assets with hasEconomicPurpose := .yes }) "assembly-may-designate-public-body" = some .no ∧
    result (assetRules { assets with nomination := {} }) "members-acquire-equal-shares" = some .unknown := by decide

theorem fallbackAndLiquidationRespectBeneficiariesAndInsolvency :
    effectTime (assetRules assets) "members-acquire-equal-shares" = some 20 ∧
    result (assetRules { assets with membershipListComplete := .no }) "members-acquire-equal-shares" = some .unknown ∧
    result (assetRules assets) "liquidation-required" = some .yes ∧
    result (assetRules { assets with insolvencyOpenedOverAssets := .yes }) "liquidation-required" = some .no ∧
    effectTime (assetRules fiscusAssets) "assets-fall-to-seat-fiscus" = some 24 ∧
    result (assetRules fiscusAssets) "fiscus-succession-rules-apply" = some .yes ∧
    result (assetRules fiscusAssets) "fiscus-must-use-assets-for-purpose-if-possible" = some .yes ∧
    result (assetRules fiscusAssets) "liquidation-required" = some .no := by decide

private def demo (id description : String) (date : Tick) (findings : List (Branch String)) : PackageCase :=
  { id := s!"adiss-{id}", description, findings, asOf := some date }

def package : Package := {
  id := "association-dissolution", title := "Vereinsauflösung, Entziehung und Vermögensanfall",
  cases := [
    demo "dissolution" "Drei Ja-Stimmen, eine Nein-Stimme und eine Enthaltung tragen bei ordnungsgemäßer Berufung die Vereinsauflösung." 50
      (voluntaryDissolutionRules dissolution),
    demo "dissolution-below" "Die drei abgegebenen Sachstimmen ergeben zwei Ja-Stimmen. Die Satzung weicht von § 41 nicht ab." 50
      (voluntaryDissolutionRules simpleMajority),
    demo "dissolution-charter" "Das gleiche Stimmergebnis erfüllt eine wirksame abweichende Satzungsmehrheit." 50
      (voluntaryDissolutionRules { simpleMajority with majority := .charter .yes .yes }),
    demo "dissolution-charter-procedure" "Die Satzung lässt ein wirksam abweichendes Beschlussverfahren außerhalb der Versammlung zu. Die gesetzliche Dreiviertelmehrheit bleibt maßgeblich und ist erreicht." 50
      (voluntaryDissolutionRules separateBallotProcedure),
    demo "opening" "Das Gericht eröffnet das Insolvenzverfahren. Eine vorbehaltliche Fortsetzung nach Insolvenzende liegt später vor." 50
      (insolvencyRules proceeding),
    demo "denial" "Der Eröffnungsantrag wird mangels Masse rechtskräftig abgewiesen." 50 (insolvencyRules refusal),
    demo "denial-before-finality" "Der Beschluss zur Abweisung mangels Masse ist belegt. Seine Rechtskraft tritt einen Tag nach der Bewertung ein." 23
      (insolvencyRules { refusal with asOf := 23 }),
    demo "petition-only" "Der Antrag ist gestellt. Die Akte belegt weder eine Eröffnung noch eine rechtskräftige Abweisung zur Bewertung." 50
      (insolvencyRules { refusal with finalDenialForLackOfEstate := noneRecorded }),
    demo "capacity-during-insolvency" "Eine wirksame Satzungsbestimmung trägt bei Eröffnung den Fortbestand als nicht rechtsfähiger Verein." 26
      (insolvencyRules { planResumed with asOf := 26 }),
    demo "capacity-recovered" "Der Fortbestand ist satzungsgemäß. Ein bestätigter bestandswahrender Plan führt zur Aufhebung und die Versammlung beschließt danach die Fortsetzung als rechtsfähiger Verein." 50
      (insolvencyRules planResumed),
    demo "resumption-early" "Die Fortsetzung wird vor der qualifizierten Verfahrensbeendigung beschlossen." 50
      (insolvencyRules { proceeding with continuationResolution := some (continuation 30) }),
    demo "resumption-other" "Das Insolvenzverfahren endet aus einem anderen Grund als den in § 42 Abs. 1 Satz 2 bezeichneten Gründen." 50
      (insolvencyRules { proceeding with termination := only (.other (actual "Andere Einstellung" 35)) }),
    demo "insolvency-contradiction" "Dieselbe Verfahrensakte behauptet wirksame Eröffnung und rechtskräftige Abweisung des Eröffnungsantrags." 50
      (insolvencyRules { proceeding with finalDenialForLackOfEstate := refusal.finalDenialForLackOfEstate }),
    demo "board-delay" "Der Vorstand verzögert den gebotenen Antrag. Ein Verschuldensbefund und ein dadurch verursachter Gläubigerschaden sind belegt." 50
      (boardDutyRules boardDuty),
    demo "board-over-indebted" "Zahlungsunfähigkeit ist verneint. Überschuldung ist festgestellt und der Antrag wird nicht verspätet gestellt." 50
      (boardDutyRules { boardDuty with unableToPay := .no, overIndebted := .yes, applicationDelayed := .no }),
    demo "board-causation-open" "Der Gläubigerschaden liegt vor. Seine Verursachung durch die Verzögerung bleibt offen." 50
      (boardDutyRules { boardDuty with causedByDelay := .unknown }),
    demo "withdrawal" "Der Verein mit verliehener Rechtsfähigkeit verfolgt einen satzungsfremden Zweck. Eine wirksame Entziehung aus dem Sitzland Sachsen liegt vor." 50
      (withdrawalRules withdrawal),
    demo "withdrawal-registered" "Der Verein wurde eingetragen und erlangte seine Rechtsfähigkeit ausdrücklich nicht durch staatliche Verleihung." 50
      (withdrawalRules { withdrawal with grantedCapacity := .no }),
    demo "withdrawal-seat-open" "Staatliche Verleihung und die andere Zweckverfolgung sind festgestellt. Das maßgebliche Sitzland fehlt." 50
      (withdrawalRules { withdrawal with seatState := none }),
    demo "withdrawal-decision-absent" "Die Entziehungsvoraussetzungen liegen vor. Eine Entziehungsentscheidung ist ausdrücklich nicht ergangen." 50
      (withdrawalRules { withdrawal with decision := noneRecorded }),
    demo "designated" "Die Satzung bestimmt die Stiftung F unmittelbar zur Anfallberechtigten." 50
      (assetRules { assets with nomination := designate .charter [.person "Stiftung F"] }),
    demo "designated-late" "Eine neue unmittelbare Satzungsbestimmung tritt erst nach dem für den Anfall maßgeblichen Auflösungsereignis hinzu." 50
      (assetRules { assets with nomination := lateCharterNomination }),
    demo "designated-organ" "Ein durch Satzung ermächtigtes Organ bestimmt wirksam den Anfallberechtigten A." 50
      (assetRules { assets with nomination := designate .charterOrgan [.person "A"], charterAuthorizesOrgan := .yes }),
    demo "designated-public" "Die Mitgliederversammlung des nichtwirtschaftlichen Vereins weist das Vermögen ohne Sonderregel in der Satzung einer öffentlichen Anstalt zu." 50
      (assetRules { assets with nomination := designate .publicAssembly [.publicInstitution "Anstalt A"] }),
    demo "designated-private" "Die Versammlung wählt über den Sonderpfad des § 45 Abs. 2 Satz 2 eine Privatperson." 50
      (assetRules { assets with nomination := designate .publicAssembly [.person "A"] }),
    demo "designation-open" "Die Akte lässt offen, ob eine wirksame Bestimmung der Anfallberechtigten besteht." 50
      (assetRules { assets with nomination := {} }),
    demo "equal-members" "Eine wirksame Bestimmung fehlt. Der Verein diente ausschließlich Mitgliederinteressen und drei Mitglieder beim Ereignis sind festgestellt." 50
      (assetRules assets),
    demo "members-open" "Ausschließliche Mitgliederinteressen sind festgestellt. Die Liste der Mitglieder am Ereignis ist unvollständig." 50
      (assetRules { assets with membershipListComplete := .no }),
    demo "fiscus" "Der Verein diente laut Satzung nicht ausschließlich Mitgliederinteressen. Eine Bestimmung fehlt. Der Sitzlandfiskus in Sachsen erhält den Anfall." 50
      (assetRules fiscusAssets),
    demo "liquidation-insolvency" "Anfall an Nichtfiskus ist belegt. Für das Vermögen greift eine bereits wirksame Insolvenzeröffnung ein." 50
      (assetRules { assets with insolvencyOpenedOverAssets := .yes }),
    demo "liquidation-insolvency-open" "Anfall an Nichtfiskus ist belegt. Die insolvenzrechtliche Frage ist offen." 50
      (assetRules { assets with insolvencyOpenedOverAssets := .unknown })] }

end GermanLegalLean.BGB.AssociationDissolution
