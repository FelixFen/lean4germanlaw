import GermanLegalLean.Statutes.BGB.MaritalPropertyApproval

namespace GermanLegalLean.BGB.CommunitySoleApproval

open FamilySupport
open MarriageImpediments (Key)
open KinshipAndParentage (Event)
open MaritalPropertyAdministration (ProtectedTransaction)
open MaritalPropertyApproval (Notice Demand DemandHistory)

abbrev bindingSource := "bgb.1427.1.1.corresponding-contract-review-under-1366-1"
abbrev requestSource := "bgb.1427.1.1.corresponding-demand-and-deadline-under-1366-3"
abbrev refusalSource := "bgb.1427.1.1.corresponding-ineffectiveness-on-refusal-under-1366-4"
abbrev unilateralSource := "bgb.1427.1.1.corresponding-ineffectiveness-of-unilateral-act-under-1367"
abbrev withdrawalSource := "bgb.1427.2.1.third-party-may-withdraw-until-approval"
abbrev knownPoolSource := "bgb.1427.2.2.false-claim-of-consent-when-community-known"
abbrev knownAbsenceSource := "bgb.1427.2.2.known-lack-of-consent-bars-withdrawal"
abbrev assertSource := "bgb.1428.1.other-spouse-may-assert-pool-right-against-third-party"
abbrev independentAssertionSource := "bgb.1428.1.assertion-does-not-require-managers-cooperation"

structure ThirdKnowledge where
  contract : String
  otherParty : String
  atConclusion : Tick
  knewOperativeCommunity : Evidence := .unknown
  managerFalselyClaimedOtherSpousesConsent : Evidence := .unknown
  knewRequiredConsentAbsent : Evidence := .unknown
  deriving Repr

def ThirdKnowledge.sameTarget (k : ThirdKnowledge) (p : ProtectedTransaction) : Bool :=
  k.contract == p.id && k.otherParty == p.otherParty && k.atConclusion == p.atTime

def ThirdKnowledge.matches (k : ThirdKnowledge) (p : ProtectedTransaction) (source : String) : Guard :=
  if k.sameTarget p then .top
  else gap source "Kenntnisbelege erfassen den konkreten Vertragspartner bei seinem Vertragsschluss"

def ThirdKnowledge.communityKnownFor (k : ThirdKnowledge) (source : String) : Guard :=
  fact source "Dritter kannte die bestehende Gütergemeinschaft bei Vertragsschluss" k.knewOperativeCommunity

def ThirdKnowledge.falseClaimFor (k : ThirdKnowledge) (source actor : String) : Guard :=
  fact source (actor ++ " behauptete wahrheitswidrig die Einwilligung des anderen Ehegatten")
    k.managerFalselyClaimedOtherSpousesConsent

def ThirdKnowledge.consentAbsenceKnownFor (k : ThirdKnowledge) (source : String) : Guard :=
  fact source "Dritter kannte die fehlende erforderliche Einwilligung bei Vertragsschluss" k.knewRequiredConsentAbsent

def ThirdKnowledge.withFalseClaimDespiteKnowledgeFor (k : ThirdKnowledge) (pool absence actor : String) : Guard :=
  .all [k.communityKnownFor pool,k.falseClaimFor pool actor,.deny (k.consentAbsenceKnownFor absence)]

def ThirdKnowledge.permitsFor (k : ThirdKnowledge) (p : ProtectedTransaction) (withdrawal pool absence actor : String) : Guard :=
  if k.sameTarget p then
    .all [k.matches p withdrawal,.any [.deny (k.communityKnownFor pool),k.withFalseClaimDespiteKnowledgeFor pool absence actor]]
  else k.matches p withdrawal

structure SubstituteOrder where
  marriage : Key
  contract : String
  court : String
  order : String
  granted : Event
  competentFamilyCourtForThisOrder : Evidence := .unknown
  substitutesConsentInThisParticularCase : Evidence := .unknown
  deriving Repr

inductive Change where
  | spousesDeclaration (result : MaritalPropertyApproval.Decision) (communication : Notice)
  | thirdWithdrawal (communication : Notice)
  | courtSubstitution (order : SubstituteOrder)
  | reportedSubstitution (order : SubstituteOrder) (communication : Notice) (reportedExactlyThisOrder : Evidence)
      (orderPrecededEmissionWithinSameTick : Evidence)
  deriving Repr

def Change.time : Change → Option Tick
  | .spousesDeclaration _ n | .thirdWithdrawal n | .reportedSubstitution _ n _ _ => some n.stamp.time
  | .courtSubstitution order => order.granted.time

def Change.id : Change → String
  | .spousesDeclaration _ n | .thirdWithdrawal n | .reportedSubstitution _ n _ _ => n.id
  | .courtSubstitution order => order.order

def Change.concerns (e : Change) (p : ProtectedTransaction) : Bool :=
  match e with
  | .spousesDeclaration _ n | .thirdWithdrawal n | .reportedSubstitution _ n _ _ => n.contract == p.id
  | .courtSubstitution order => order.contract == p.id && order.marriage == p.marriage

def Change.onlyToManager (e : Change) (p : ProtectedTransaction) : Bool :=
  match e with
  | .spousesDeclaration _ note => note.recipient == p.actor
  | _ => false

def ThirdKnowledge.communityKnown (k : ThirdKnowledge) : Guard :=
  k.communityKnownFor knownPoolSource

def ThirdKnowledge.falseClaim (k : ThirdKnowledge) : Guard :=
  k.falseClaimFor knownPoolSource "Der Verwalter"

def ThirdKnowledge.consentAbsenceKnown (k : ThirdKnowledge) : Guard :=
  k.consentAbsenceKnownFor knownAbsenceSource

def ThirdKnowledge.withFalseClaimDespiteKnowledge (k : ThirdKnowledge) : Guard :=
  k.withFalseClaimDespiteKnowledgeFor knownPoolSource knownAbsenceSource "Der Verwalter"

def ThirdKnowledge.permits (k : ThirdKnowledge) (p : ProtectedTransaction) : Guard :=
  k.permitsFor p withdrawalSource knownPoolSource knownAbsenceSource "Der Verwalter"

def SubstituteOrder.existsAtAnnouncementFor (o : SubstituteOrder) (n : Notice) (correct sameTick : Evidence) (source : String) : Guard :=
  match o.granted.time with
  | some issued =>
    if issued < n.stamp.madeAt then .top
    else if issued == n.stamp.madeAt then
      fact source "Innerhalb derselben Zeitmarke erging der Ersetzungsbeschluss vor Abgabe der Mitteilung" sameTick
    else if correct == .yes then
      fact source "Die Behauptung, gerade dieser Beschluss sei mitgeteilt worden, widerspricht seiner erst späteren Anordnung" .disputed
    else .check "Der mitzuteilende Ersetzungsbeschluss lag bei Abgabe der Mitteilung bereits vor" false
  | none => gap source "Erlass des Ersetzungsbeschlusses liegt vor Abgabe der Mitteilung"

def SubstituteOrder.existsAtAnnouncement (o : SubstituteOrder) (n : Notice)
    (correct sameTick : Evidence) : Guard :=
  o.existsAtAnnouncementFor n correct sameTick requestSource

structure Resolution where
  change : Change
  support : Guard

end GermanLegalLean.BGB.CommunitySoleApproval

namespace GermanLegalLean.BGB.CommunityConsentProcedure

open FamilySupport CommunitySoleApproval
open MaritalPropertyAdministration (ProtectedTransaction)
open MaritalPropertyApproval (Notice Demand DemandHistory)

structure Sources where
  binding : String := bindingSource
  request : String := requestSource
  refusal : String := refusalSource
  withdrawal : String := withdrawalSource
  knownPool : String := knownPoolSource
  knownAbsence : String := knownAbsenceSource
  actor : String := "Der Verwalter"
  contractingActor : String := "der verwaltende Ehegatte"
  contractingRecipient : String := "dem verwaltenden Ehegatten"
  earlierDecisionId : String := "aufforderung-macht-entscheidung-gegenueber-verwalter-unwirksam"

/-- Einwilligungspflicht und gerichtliche Ersetzbarkeit folgen aus dem jeweiligen Tatbestand.
    Zugang, Frist und Entwicklung der Genehmigung werden gemeinsam ausgewertet. -/
structure Process where
  communicationKey : ProtectedTransaction
  substantiveScope : Guard
  courtScope : SubstituteOrder → Guard
  assessment : Tick
  asOf : Tick
  contractEstablished : Evidence
  demand : DemandHistory
  knowledge : Option ThirdKnowledge
  file : List Change
  allLegallyRelevantEventsKnown : Evidence
  sources : Sources := {}

def Process.scopedFile (r : Process) : List Change :=
  r.file.filter (·.concerns r.communicationKey)

def Process.scopedDemand (r : Process) : DemandHistory :=
  match r.demand with
  | .recorded d => if d.notice.contract == r.communicationKey.id then r.demand else .unknown
  | _ => r.demand

private def strictlyChronological : List Change → Bool
  | [] => true
  | [single] => single.time.isSome
  | a :: b :: tail =>
    (match a.time,b.time with
     | some first,some second => first < second
     | _,_ => false) && strictlyChronological (b :: tail)

def Process.sequence (r : Process) : Guard :=
  let effectTimes := r.scopedFile.filter (fun e => e.time.all (· ≤ r.assessment))
  let sources := if (effectTimes.map (·.id)).Nodup then Guard.top
    else fact r.sources.request "Dieselbe Erklärung oder Entscheidung ist in der relevanten Akte widersprüchlich zugeordnet" .disputed
  .all [sources,
    if strictlyChronological effectTimes && (match r.scopedDemand with
      | .recorded demand => r.assessment < demand.notice.stamp.time ||
          effectTimes.all (fun e => e.time != some demand.notice.stamp.time)
      | _ => true) then .top
    else gap r.sources.binding "Die zeitliche Reihenfolge aller maßgeblichen Erklärungen ist eindeutig festgestellt"]

def Process.initial (r : Process) : Guard :=
  let base := r.communicationKey
  .all [
    r.substantiveScope,
    .check "Der bezeichnete Vertragspartner und der über den Abschluss hinausreichende Prüfzeitraum sind bestimmt"
      (!r.communicationKey.otherParty.isEmpty && !base.marriage.contains r.communicationKey.otherParty &&
        base.atTime ≤ r.assessment && r.assessment ≤ r.asOf),
    fact r.sources.binding "Es wurde gerade der konkret zustimmungsbedürftige Vertrag geschlossen" r.contractEstablished,
    r.sequence]

def Process.requestAt (r : Process) (eligible : Guard) (atTime : Tick) : Guard :=
  .all [eligible,r.scopedDemand.applicable r.communicationKey atTime]

def Process.expired (r : Process) (eligible : Guard) (atTime : Tick) : Guard :=
  .all [eligible,r.scopedDemand.expired r.communicationKey atTime]

def Process.knowledgeGuard (r : Process) : Guard :=
  match r.knowledge with
  | some information => information.permitsFor r.communicationKey r.sources.withdrawal r.sources.knownPool r.sources.knownAbsence r.sources.actor
  | none => gap r.sources.withdrawal "Kenntnis von der Gütergemeinschaft und etwa behaupteter Einwilligung ist geprüft"

def Process.bindsOrder (r : Process) (o : SubstituteOrder) (atTime : Tick) : Guard := .all [
  r.courtScope o,
  .check "Gericht und Beschluss sind in genau dieser Gütergemeinschaft und für diesen Vertrag bezeichnet"
    (o.marriage == r.communicationKey.marriage && o.contract == r.communicationKey.id && !o.court.isEmpty && !o.order.isEmpty),
  o.granted.byCutoff r.sources.request "Der konkret zugeordnete Ersetzungsbeschluss ist rechtlich ergangen" atTime,
  (match o.granted.time with
  | some issued =>
    if issued == r.communicationKey.atTime then
      gap r.sources.request "Die Reihenfolge von Vertragsschluss und Ersetzung der nachträglichen Genehmigung ist eindeutig"
    else .check "Der Ersetzungsbeschluss zur nachträglichen Genehmigung folgt auf den Vertragsschluss"
      (r.communicationKey.atTime < issued)
  | none => gap r.sources.request "Der Ersetzungsbeschluss zur nachträglichen Genehmigung ist zeitlich eingeordnet"),
  fact r.sources.request "Das bezeichnete Gericht war für diesen Ersetzungsbeschluss als Familiengericht zuständig"
    o.competentFamilyCourtForThisOrder,
  fact r.sources.request "Dieser Beschluss ersetzt die konkret betroffene Genehmigung nach dem maßgeblichen Verfahren"
    o.substitutesConsentInThisParticularCase]

def Process.changeGuard (r : Process) (canDemand : Guard) (e : Change) (time : Tick) : Guard :=
  let p := r.communicationKey
  match e with
  | .spousesDeclaration _ n => .all [n.binding p r.sources.binding time,
    .check "Die Genehmigungserklärung stammt vom anderen Ehegatten" (n.sender == p.protectedSpouse),
    .any [.check "Der Dritte ist der Empfänger" (n.recipient == p.otherParty),
      .all [.check ("Der Erklärungsempfänger ist " ++ r.sources.contractingActor) (n.recipient == p.actor),
        .deny (r.requestAt canDemand time)]]]
  | .thirdWithdrawal n => .all [n.binding p r.sources.withdrawal time,
    .check "Der bezeichnete Dritte widerruft gegenüber dem Vertragspartner oder dem anderen beteiligten Ehegatten"
      (n.sender == p.otherParty && (n.recipient == p.actor || n.recipient == p.protectedSpouse)),
    r.knowledgeGuard]
  | .courtSubstitution o => .all [r.bindsOrder o time,.deny (r.requestAt canDemand time)]
  | .reportedSubstitution o n correct sameTick => .all [r.bindsOrder o time,n.binding p r.sources.request time,
    .check "Der Vertragsschließende gibt dem Dritten den genau bezeichneten Ersetzungsbeschluss bekannt"
      (n.sender == p.actor && n.recipient == p.otherParty),
    o.existsAtAnnouncementFor n correct sameTick r.sources.request,
    fact r.sources.request "Die Mitteilung betrifft genau diesen gerichtlichen Beschluss" correct,
    r.requestAt canDemand time]

def Process.requestInvalidates (r : Process) (canDemand : Guard) (e : Change) (time : Tick) : Guard :=
  match r.scopedDemand,e.time with
  | .recorded d,some event =>
    if e.onlyToManager r.communicationKey && event < d.notice.stamp.time then r.requestAt canDemand time else .bottom
  | _,_ => .bottom

def Process.live (r : Process) (canDemand : Guard) (record : Resolution) (time : Tick) : Guard :=
  match record.change.time with
  | some event => .all [record.support,.check "Entscheidung liegt bis zum Prüfzeitpunkt vor" (event ≤ time),
    .deny (r.requestInvalidates canDemand record.change time)]
  | none => gap r.sources.binding "Zeitlich eingeordnete Erklärung oder gerichtliche Entscheidung ist festgestellt"

def Process.unresolvedThrough (r : Process) (canDemand : Guard) (prior : List Resolution) (time : Tick) : Guard :=
  .all [fact r.sources.binding "Die für diesen Vertrag maßgeblichen Erklärungen und Gerichtsentscheidungen sind bis zur beurteilten Zeit vollständig erfasst"
      (if r.allLegallyRelevantEventsKnown == .no then .unknown else r.allLegallyRelevantEventsKnown),
    .deny (.any (prior.map fun event => r.live canDemand event time))]

private def Process.calculate (r : Process) (canDemand : Guard) : List Resolution :=
  r.scopedFile.foldl (fun earlier change =>
    let supported := match change.time with
      | some time => .all [
        r.initial,
        if time == r.communicationKey.atTime then gap r.sources.binding "Reihenfolge von Abschluss und späterer Erklärung ist bestimmt"
        else .check "Spätere Erklärung oder Entscheidung folgt auf den Vertrag und liegt bis zur Prüfung vor"
          (r.communicationKey.atTime < time && time ≤ r.assessment),
        r.changeGuard canDemand change time,
        .deny (r.expired canDemand time),
        r.unresolvedThrough canDemand earlier time]
      | none => gap r.sources.binding "Die zeitliche Einordnung des zum Vertrag belegten Ereignisses liegt vor"
    earlier ++ [⟨change,supported⟩]) []

def Process.qualifiesToDemand (r : Process) : Guard :=
  match r.scopedDemand with
  | .recorded d =>
    let receipt := d.notice.stamp.time
    if r.assessment < receipt then .top else
      let earlier := {r with
        demand := .noneTraced .yes
        assessment := receipt
        file := r.scopedFile.filter (fun event => event.time.all (· < receipt))}
      let enduring := (earlier.calculate .top).filter (fun record => !record.change.onlyToManager r.communicationKey)
      .all [
        .assumed "Eine vorangehende, unmittelbar gegenüber dem Dritten wirksame Entscheidung oder ein wirksamer Widerruf bleibt für die Aufforderung maßgeblich"
          true [r.sources.request],
        earlier.unresolvedThrough .top enduring receipt]
  | _ => .top

def Process.replay (r : Process) : List Resolution :=
  r.calculate r.qualifiesToDemand

def Process.pending (r : Process) : Guard :=
  let applies := r.qualifiesToDemand
  .all [r.initial,.deny (r.expired applies r.assessment),r.unresolvedThrough applies r.replay r.assessment]

def Process.deemedRefused (r : Process) : Guard :=
  let applies := r.qualifiesToDemand
  .all [r.initial,r.expired applies r.assessment,r.unresolvedThrough applies r.replay r.assessment]

def Process.rules (r : Process) : List (Branch String) :=
  let scope := r.communicationKey.id
  let time := some r.assessment
  let requestEligible := r.qualifiesToDemand
  let active := r.requestAt requestEligible r.assessment
  let (receipt,deadline) := match r.scopedDemand with
    | .recorded d => (some d.notice.stamp.time,d.firstMomentAfterTwoWeeks)
    | _ => (none,none)
  let standard := [
    emit "gesamtgutsvertrag-haengt-von-genehmigung-ab" scope
      "Der ohne die erforderliche Einwilligung geschlossene Vertrag hängt im geprüften Umfang von der Genehmigung ab."
      [r.sources.binding] r.pending time,
    emit "aufforderung-genehmigung-gegenueber-drittem-und-zweiwochenfrist" scope
      "Mit Empfang der Aufforderung ist die Genehmigung dem Dritten innerhalb der Zweiwochenfrist zu erklären."
      [r.sources.request] (.all [r.initial,active]) receipt,
    emit "fehlende-rechtzeitige-genehmigung-gilt-als-verweigerung" scope
      "Mangels fristgerechter Genehmigung gilt diese als verweigert. Der Vertrag ist im geprüften Umfang unwirksam."
      [r.sources.request,r.sources.refusal] r.deemedRefused deadline,
    emit "dritter-kann-gesamtgutsvertrag-vor-genehmigung-widerrufen" scope
      "Der Dritte kann den Vertrag bei erfüllter Kenntnisprüfung bis zur Genehmigung widerrufen."
      [r.sources.withdrawal,r.sources.knownPool,r.sources.knownAbsence] (.all [r.pending,r.knowledgeGuard]) time]
  let known := match r.knowledge with
    | some info =>
      let assumed := info.sameTarget r.communicationKey
      let admissible := if assumed then
        .all [r.pending,info.matches r.communicationKey r.sources.knownPool,
          info.withFalseClaimDespiteKnowledgeFor r.sources.knownPool r.sources.knownAbsence r.sources.actor]
        else .all [r.pending,info.matches r.communicationKey r.sources.knownPool]
      let precluded := if assumed then
        .all [r.pending,info.matches r.communicationKey r.sources.knownAbsence,
          info.communityKnownFor r.sources.knownPool,info.falseClaimFor r.sources.knownPool r.sources.actor,
          info.consentAbsenceKnownFor r.sources.knownAbsence]
        else .all [r.pending,info.matches r.communicationKey r.sources.knownAbsence]
      [emit "widerruf-bei-kenntnis-der-guetergemeinschaft-und-falscher-behauptung" scope
        "Trotz Kenntnis der Gütergemeinschaft steht dem Dritten bei der bezeichneten Falschbehauptung der Widerruf offen."
        [r.sources.knownPool] admissible time,
       emit "bekannter-einwilligungsmangel-schliesst-widerruf-trotz-falscher-behauptung-aus" scope
        "Die bei Vertragsschluss belegte Kenntnis der fehlenden Einwilligung schließt unter den geprüften Umständen den Widerruf aus."
        [r.sources.knownAbsence] precluded time]
    | none => []
  standard ++ known ++ r.replay.flatMap (fun answer =>
    let held := r.live requestEligible answer r.assessment
    let note := scope ++ " / " ++ answer.change.id
    let when := answer.change.time
    let effects := match answer.change with
      | .thirdWithdrawal _ => [emit "dritter-hat-gesamtgutsvertrag-widerrufen" note
        "Der Dritte hat den Vertrag vor der Genehmigung unter den gesetzlichen Voraussetzungen widerrufen."
        [r.sources.withdrawal] held when]
      | .spousesDeclaration .refusal _ => [emit "gesamtgutsvertrag-wegen-verweigerung-unwirksam" note
        "Die wirksame Verweigerung der Genehmigung lässt den Vertrag im geprüften Umfang unwirksam."
        [r.sources.refusal] held when]
      | _ => [emit "gesamtgutsvertrag-genehmigung-wirksam" note
        "Die nachträgliche Genehmigung trägt die Wirksamkeit dieses Vertrags im geprüften Zustimmungsumfang."
        [r.sources.binding] held when]
    effects ++ (match answer.change with
      | .spousesDeclaration _ _ => [emit r.sources.earlierDecisionId note
        ("Durch Empfang der einschlägigen Aufforderung verliert die frühere Erklärung gegenüber " ++ r.sources.contractingRecipient ++ " ihre Wirkung.")
        [r.sources.request] (.all [answer.support,r.requestInvalidates requestEligible answer.change r.assessment]) receipt]
      | .reportedSubstitution o n _ _ =>
        [emit "gerichtliche-ersetzung-dem-dritten-rechtzeitig-mitgeteilt" note
          "Der konkret bezeichnete gerichtliche Ersetzungsbeschluss wurde innerhalb der Frist dem Dritten mitgeteilt."
          [r.sources.request] held when,
         emit "gerichtliche-ersetzung-mangels-rechtzeitiger-mitteilung-unwirksam" note
          "Der Ersetzungsbeschluss wirkt mangels fristgerechter Mitteilung für diesen Vertrag nicht. Die Genehmigung gilt als verweigert."
          [r.sources.request,r.sources.refusal] (.all [r.deemedRefused,r.bindsOrder o r.assessment,r.expired requestEligible n.stamp.time])
          deadline]
      | .courtSubstitution o => [emit "gerichtliche-ersetzung-ohne-rechtzeitige-mitteilung-unwirksam" note
        "Der nach Aufforderung maßgebliche Ersetzungsbeschluss wurde nicht fristgerecht mitgeteilt. Die Genehmigung gilt als verweigert."
        [r.sources.request,r.sources.refusal] (.all [r.deemedRefused,r.bindsOrder o r.assessment]) deadline]
      | _ => []))

end GermanLegalLean.BGB.CommunityConsentProcedure
