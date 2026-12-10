import GermanLegalLean.Statutes.BGB.CommunitySoleManagement
import GermanLegalLean.Statutes.BGB.MaritalPropertyApproval

namespace GermanLegalLean.BGB.CommunitySoleApproval

open FamilySupport CommunityAssetHoldings CommunitySoleManagement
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

inductive PriorConsent where
  | given (permission : PriorAssent)
  | expresslyMissing (noPriorConsentEstablished : Evidence)
  | unknown | disputed
  deriving Repr

def PriorConsent.present (p : PriorConsent) (t : Transaction) (source : String) : Guard :=
  match p with
  | .given evidence =>
    if evidence.marriage == t.management.community.marriage && evidence.transaction == t.id && evidence.author == t.management.other then
      evidence.covers t source
    else gap source "Frühere Einwilligung ist demselben Geschäft und demselben Ehegatten zugeordnet"
  | .expresslyMissing .yes => fact source "Die konkret erforderliche vorherige Einwilligung lag vor" .no
  | .expresslyMissing .disputed | .disputed => fact source "Die Einwilligung in dieses Rechtsgeschäft ist streitig" .disputed
  | _ => gap source "Das Vorliegen der konkret erforderlichen Einwilligung wurde geprüft"

structure ThirdKnowledge where
  contract : String
  otherParty : String
  atConclusion : Tick
  knewOperativeCommunity : Evidence := .unknown
  managerFalselyClaimedOtherSpousesConsent : Evidence := .unknown
  knewRequiredConsentAbsent : Evidence := .unknown
  deriving Repr

def ThirdKnowledge.matches (k : ThirdKnowledge) (p : ProtectedTransaction) (source : String) : Guard :=
  if k.contract == p.id && k.otherParty == p.otherParty && k.atConclusion == p.atTime then .top
  else gap source "Kenntnisbelege erfassen den konkreten Vertragspartner bei seinem Vertragsschluss"

def ThirdKnowledge.communityKnown (k : ThirdKnowledge) : Guard :=
  fact knownPoolSource "Dritter kannte die bestehende Gütergemeinschaft bei Vertragsschluss" k.knewOperativeCommunity

def ThirdKnowledge.falseClaim (k : ThirdKnowledge) : Guard :=
  fact knownPoolSource "Der Verwalter behauptete wahrheitswidrig die Einwilligung des anderen Ehegatten"
    k.managerFalselyClaimedOtherSpousesConsent

def ThirdKnowledge.consentAbsenceKnown (k : ThirdKnowledge) : Guard :=
  fact knownAbsenceSource "Dritter kannte die fehlende erforderliche Einwilligung bei Vertragsschluss" k.knewRequiredConsentAbsent

def ThirdKnowledge.withFalseClaimDespiteKnowledge (k : ThirdKnowledge) : Guard :=
  .all [k.communityKnown,k.falseClaim,.deny k.consentAbsenceKnown]

def ThirdKnowledge.permits (k : ThirdKnowledge) (p : ProtectedTransaction) : Guard :=
  .all [k.matches p withdrawalSource,.any [.deny k.communityKnown,k.withFalseClaimDespiteKnowledge]]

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

structure ContractReview where
  transaction : Transaction
  outsideParty : String
  assessment : Tick
  contractEstablished : Evidence := .unknown
  priorPermission : PriorConsent
  demand : DemandHistory
  knowledge : Option ThirdKnowledge := none
  file : List Change := []
  allLegallyRelevantEventsKnown : Evidence := .unknown
  deriving Repr

/-- These fields are used by the existing notice and request checks. The substantive
    consent condition remains the separate evidence from the community transaction. -/
def ContractReview.communicationKey (r : ContractReview) : ProtectedTransaction :=
  let t := r.transaction
  ⟨t.management.community.marriage,t.id,t.management.manager,t.management.other,r.outsideParty,t.target,
    t.management.community.reviewedAt,.undertake,.outside,.unknown⟩

def ContractReview.scopedFile (r : ContractReview) : List Change :=
  r.file.filter (·.concerns r.communicationKey)

def ContractReview.scopedDemand (r : ContractReview) : DemandHistory :=
  match r.demand with
  | .recorded d => if d.notice.contract == r.transaction.id then r.demand else .unknown
  | _ => r.demand

private def strictlyChronological : List Change → Bool
  | [] => true
  | [single] => single.time.isSome
  | a :: b :: tail =>
    (match a.time,b.time with
     | some first,some second => first < second
     | _,_ => false) && strictlyChronological (b :: tail)

def ContractReview.sequence (r : ContractReview) : Guard :=
  let effectTimes := r.scopedFile.filter (fun e => e.time.all (· ≤ r.assessment))
  let sources := if (effectTimes.map (·.id)).Nodup then Guard.top
    else fact requestSource "Dieselbe Erklärung oder Entscheidung ist in der relevanten Akte widersprüchlich zugeordnet" .disputed
  .all [sources,
    if strictlyChronological effectTimes && (match r.scopedDemand with
      | .recorded demand => r.assessment < demand.notice.stamp.time ||
          effectTimes.all (fun e => e.time != some demand.notice.stamp.time)
      | _ => true) then .top
    else gap bindingSource "Die zeitliche Reihenfolge aller maßgeblichen Erklärungen ist eindeutig festgestellt"]

def ContractReview.initial (r : ContractReview) : Guard :=
  let base := r.communicationKey
  .all [
    r.transaction.requiresConsent,.deny (r.priorPermission.present r.transaction bindingSource),
    .check "Der bezeichnete Vertragspartner und der über den Abschluss hinausreichende Prüfzeitraum sind bestimmt"
      (!r.outsideParty.isEmpty && !base.marriage.contains r.outsideParty &&
        base.atTime ≤ r.assessment && r.assessment ≤ r.transaction.management.community.agreement.contract.asOf),
    fact bindingSource "Es wurde gerade der konkret zustimmungsbedürftige Vertrag geschlossen" r.contractEstablished,
    r.sequence]

def ContractReview.requestAt (r : ContractReview) (eligible : Guard) (atTime : Tick) : Guard :=
  .all [eligible,r.scopedDemand.applicable r.communicationKey atTime]

def ContractReview.expired (r : ContractReview) (eligible : Guard) (atTime : Tick) : Guard :=
  .all [eligible,r.scopedDemand.expired r.communicationKey atTime]

def ContractReview.knowledgeGuard (r : ContractReview) : Guard :=
  match r.knowledge with
  | some information => information.permits r.communicationKey
  | none => gap withdrawalSource "Kenntnis von der Gütergemeinschaft und etwa behaupteter Einwilligung ist geprüft"

def SubstituteOrder.bound (o : SubstituteOrder) (r : ContractReview) (atTime : Tick) : Guard := .all [
  r.transaction.forCourt,
  .check "Gericht und Beschluss sind in genau dieser Gütergemeinschaft und für diesen Vertrag bezeichnet"
    (o.marriage == r.communicationKey.marriage && o.contract == r.transaction.id && !o.court.isEmpty && !o.order.isEmpty),
  o.granted.byCutoff requestSource "Der konkret zugeordnete Ersetzungsbeschluss ist rechtlich ergangen" atTime,
  (match o.granted.time with
  | some issued =>
    if issued == r.communicationKey.atTime then
      gap requestSource "Die Reihenfolge von Vertragsschluss und Ersetzung der nachträglichen Genehmigung ist eindeutig"
    else .check "Der Ersetzungsbeschluss zur nachträglichen Genehmigung folgt auf den Vertragsschluss"
      (r.communicationKey.atTime < issued)
  | none => gap requestSource "Der Ersetzungsbeschluss zur nachträglichen Genehmigung ist zeitlich eingeordnet"),
  fact requestSource "Das bezeichnete Gericht war für diesen Ersetzungsbeschluss als Familiengericht zuständig"
    o.competentFamilyCourtForThisOrder,
  fact requestSource "Dieser Beschluss ersetzt die konkret betroffene Genehmigung nach dem maßgeblichen Verfahren"
    o.substitutesConsentInThisParticularCase]

def SubstituteOrder.existsAtAnnouncement (o : SubstituteOrder) (n : Notice) (correct sameTick : Evidence) : Guard :=
  match o.granted.time with
  | some issued =>
    if issued < n.stamp.madeAt then .top
    else if issued == n.stamp.madeAt then
      fact requestSource "Innerhalb derselben Zeitmarke erging der Ersetzungsbeschluss vor Abgabe der Mitteilung" sameTick
    else if correct == .yes then
      fact requestSource "Die Behauptung, gerade dieser Beschluss sei mitgeteilt worden, widerspricht seiner erst späteren Anordnung" .disputed
    else .check "Der mitzuteilende Ersetzungsbeschluss lag bei Abgabe der Mitteilung bereits vor" false
  | none => gap requestSource "Erlass des Ersetzungsbeschlusses liegt vor Abgabe der Mitteilung"

def ContractReview.changeGuard (r : ContractReview) (canDemand : Guard) (e : Change) (time : Tick) : Guard :=
  let p := r.communicationKey
  match e with
  | .spousesDeclaration _ n => .all [n.binding p bindingSource time,
    .check "Die Genehmigungserklärung stammt vom anderen Ehegatten" (n.sender == p.protectedSpouse),
    .any [.check "Der Dritte ist der Empfänger" (n.recipient == p.otherParty),
      .all [.check "Der Erklärungsempfänger ist der verwaltende Ehegatte" (n.recipient == p.actor),
        .deny (r.requestAt canDemand time)]]]
  | .thirdWithdrawal n => .all [n.binding p withdrawalSource time,
    .check "Der bezeichnete Dritte widerruft gegenüber dem Vertragspartner oder dem anderen beteiligten Ehegatten"
      (n.sender == p.otherParty && (n.recipient == p.actor || n.recipient == p.protectedSpouse)),
    r.knowledgeGuard]
  | .courtSubstitution o => .all [o.bound r time,.deny (r.requestAt canDemand time)]
  | .reportedSubstitution o n correct sameTick => .all [o.bound r time,n.binding p requestSource time,
    .check "Der Vertragsschließende gibt dem Dritten den genau bezeichneten Ersetzungsbeschluss bekannt"
      (n.sender == p.actor && n.recipient == p.otherParty),
    o.existsAtAnnouncement n correct sameTick,
    fact requestSource "Die Mitteilung betrifft genau diesen gerichtlichen Beschluss" correct,
    r.requestAt canDemand time]

structure Resolution where
  change : Change
  support : Guard

def ContractReview.requestInvalidates (r : ContractReview) (canDemand : Guard) (e : Change) (time : Tick) : Guard :=
  match r.scopedDemand,e.time with
  | .recorded d,some event =>
    if e.onlyToManager r.communicationKey && event < d.notice.stamp.time then r.requestAt canDemand time else .bottom
  | _,_ => .bottom

def ContractReview.live (r : ContractReview) (canDemand : Guard) (record : Resolution) (time : Tick) : Guard :=
  match record.change.time with
  | some event => .all [record.support,.check "Entscheidung liegt bis zum Prüfzeitpunkt vor" (event ≤ time),
    .deny (r.requestInvalidates canDemand record.change time)]
  | none => gap bindingSource "Zeitlich eingeordnete Erklärung oder gerichtliche Entscheidung ist festgestellt"

def ContractReview.unresolvedThrough (r : ContractReview) (canDemand : Guard) (prior : List Resolution) (time : Tick) : Guard :=
  .all [fact bindingSource "Die für diesen Vertrag maßgeblichen Erklärungen und Gerichtsentscheidungen sind bis zur beurteilten Zeit vollständig erfasst"
      (if r.allLegallyRelevantEventsKnown == .no then .unknown else r.allLegallyRelevantEventsKnown),
    .deny (.any (prior.map fun event => r.live canDemand event time))]

private def ContractReview.calculate (r : ContractReview) (canDemand : Guard) : List Resolution :=
  r.scopedFile.foldl (fun earlier change =>
    let supported := match change.time with
      | some time => .all [
        r.initial,
        if time == r.communicationKey.atTime then gap bindingSource "Reihenfolge von Abschluss und späterer Erklärung ist bestimmt"
        else .check "Spätere Erklärung oder Entscheidung folgt auf den Vertrag und liegt bis zur Prüfung vor"
          (r.communicationKey.atTime < time && time ≤ r.assessment),
        r.changeGuard canDemand change time,
        .deny (r.expired canDemand time),
        r.unresolvedThrough canDemand earlier time]
      | none => gap bindingSource "Die zeitliche Einordnung des zum Vertrag belegten Ereignisses liegt vor"
    earlier ++ [⟨change,supported⟩]) []

def ContractReview.qualifiesToDemand (r : ContractReview) : Guard :=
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
          true [requestSource],
        earlier.unresolvedThrough .top enduring receipt]
  | _ => .top

def ContractReview.replay (r : ContractReview) : List Resolution :=
  r.calculate r.qualifiesToDemand

def ContractReview.pending (r : ContractReview) : Guard :=
  let applies := r.qualifiesToDemand
  .all [r.initial,.deny (r.expired applies r.assessment),r.unresolvedThrough applies r.replay r.assessment]

def ContractReview.deemedRefused (r : ContractReview) : Guard :=
  let applies := r.qualifiesToDemand
  .all [r.initial,r.expired applies r.assessment,r.unresolvedThrough applies r.replay r.assessment]

def ContractReview.rules (r : ContractReview) : List (Branch String) :=
  let scope := r.transaction.id
  let time := some r.assessment
  let requestEligible := r.qualifiesToDemand
  let active := r.requestAt requestEligible r.assessment
  let (receipt,deadline) := match r.scopedDemand with
    | .recorded d => (some d.notice.stamp.time,d.firstMomentAfterTwoWeeks)
    | _ => (none,none)
  let standard := [
    emit "gesamtgutsvertrag-haengt-von-genehmigung-ab" scope
      "Der ohne die erforderliche Einwilligung geschlossene Vertrag hängt im geprüften Umfang von der Genehmigung ab."
      [bindingSource] r.pending time,
    emit "aufforderung-genehmigung-gegenueber-drittem-und-zweiwochenfrist" scope
      "Mit Empfang der Aufforderung ist die Genehmigung dem Dritten innerhalb der Zweiwochenfrist zu erklären."
      [requestSource] (.all [r.initial,active]) receipt,
    emit "fehlende-rechtzeitige-genehmigung-gilt-als-verweigerung" scope
      "Mangels fristgerechter Genehmigung gilt diese als verweigert. Der Vertrag ist im geprüften Umfang unwirksam."
      [requestSource,refusalSource] r.deemedRefused deadline,
    emit "dritter-kann-gesamtgutsvertrag-vor-genehmigung-widerrufen" scope
      "Der Dritte kann den Vertrag bei erfüllter Kenntnisprüfung bis zur Genehmigung widerrufen."
      [withdrawalSource,knownPoolSource,knownAbsenceSource] (.all [r.pending,r.knowledgeGuard]) time]
  let known := match r.knowledge with
    | some info =>
      [emit "widerruf-bei-kenntnis-der-guetergemeinschaft-und-falscher-behauptung" scope
        "Trotz Kenntnis der Gütergemeinschaft steht dem Dritten bei der bezeichneten Falschbehauptung der Widerruf offen."
        [knownPoolSource] (.all [r.pending,info.matches r.communicationKey knownPoolSource,info.withFalseClaimDespiteKnowledge]) time,
       emit "bekannter-einwilligungsmangel-schliesst-widerruf-trotz-falscher-behauptung-aus" scope
        "Die bei Vertragsschluss belegte Kenntnis der fehlenden Einwilligung schließt unter den geprüften Umständen den Widerruf aus."
        [knownAbsenceSource] (.all [r.pending,info.matches r.communicationKey knownAbsenceSource,
          info.communityKnown,info.falseClaim,info.consentAbsenceKnown]) time]
    | none => []
  standard ++ known ++ r.replay.flatMap (fun answer =>
    let held := r.live requestEligible answer r.assessment
    let note := scope ++ " / " ++ answer.change.id
    let when := answer.change.time
    let effects := match answer.change with
      | .thirdWithdrawal _ => [emit "dritter-hat-gesamtgutsvertrag-widerrufen" note
        "Der Dritte hat den Vertrag vor der Genehmigung unter den gesetzlichen Voraussetzungen widerrufen."
        [withdrawalSource] held when]
      | .spousesDeclaration .refusal _ => [emit "gesamtgutsvertrag-wegen-verweigerung-unwirksam" note
        "Die wirksame Verweigerung der Genehmigung lässt den Vertrag im geprüften Umfang unwirksam."
        [refusalSource] held when]
      | _ => [emit "gesamtgutsvertrag-genehmigung-wirksam" note
        "Die nachträgliche Genehmigung trägt die Wirksamkeit dieses Vertrags im geprüften Zustimmungsumfang."
        [bindingSource] held when]
    effects ++ (match answer.change with
      | .spousesDeclaration _ _ => [emit "aufforderung-macht-entscheidung-gegenueber-verwalter-unwirksam" note
        "Durch Empfang der einschlägigen Aufforderung verliert die frühere Erklärung gegenüber dem verwaltenden Ehegatten ihre Wirkung."
        [requestSource] (.all [answer.support,r.requestInvalidates requestEligible answer.change r.assessment]) receipt]
      | .reportedSubstitution o n _ _ =>
        [emit "gerichtliche-ersetzung-dem-dritten-rechtzeitig-mitgeteilt" note
          "Der konkret bezeichnete gerichtliche Ersetzungsbeschluss wurde innerhalb der Frist dem Dritten mitgeteilt."
          [requestSource] held when,
         emit "gerichtliche-ersetzung-mangels-rechtzeitiger-mitteilung-unwirksam" note
          "Der Ersetzungsbeschluss wirkt mangels fristgerechter Mitteilung für diesen Vertrag nicht. Die Genehmigung gilt als verweigert."
          [requestSource,refusalSource] (.all [r.deemedRefused,o.bound r r.assessment,r.expired requestEligible n.stamp.time])
          deadline]
      | .courtSubstitution o => [emit "gerichtliche-ersetzung-ohne-rechtzeitige-mitteilung-unwirksam" note
        "Der nach Aufforderung maßgebliche Ersetzungsbeschluss wurde nicht fristgerecht mitgeteilt. Die Genehmigung gilt als verweigert."
        [requestSource,refusalSource] (.all [r.deemedRefused,o.bound r r.assessment]) deadline]
      | _ => []))

structure UnilateralReview where
  transaction : Transaction
  priorPermission : PriorConsent
  actuallyAnOperativeUnilateralAct : Evidence := .unknown
  deriving Repr

def UnilateralReview.invalid (r : UnilateralReview) : Guard := .all [
  r.transaction.requiresConsent,.deny (r.priorPermission.present r.transaction unilateralSource),
  fact unilateralSource "Das konkret vorgenommene Geschäft ist rechtlich einseitig" r.actuallyAnOperativeUnilateralAct]

def UnilateralReview.rule (r : UnilateralReview) : Branch String :=
  emit "einseitiges-gesamtgutsgeschaeft-ohne-einwilligung-unwirksam" r.transaction.id
    "Das einseitige Gesamtgutsgeschäft ohne die erforderliche Einwilligung ist unwirksam."
    [unilateralSource] r.invalid (some r.transaction.management.community.reviewedAt)

structure JudicialAssertion where
  transaction : Transaction
  disposition : Classification
  claimant : String
  defendant : String
  action : String
  asOf : Tick
  priorPermission : PriorConsent
  actuallyDisposedOfPreciselyThisRight : Evidence := .unknown
  noLaterApprovalThroughAssessment : Evidence := .unknown
  defendantLinkedToDisputedRight : Evidence := .unknown
  deriving Repr

def JudicialAssertion.allowed (r : JudicialAssertion) : Guard :=
  let c := r.transaction.management
  .all [r.transaction.requiresConsent,Classification.inSamePool r.disposition c.community,
    (match r.transaction.stage with
    | .disposition => .top
    | .performance _ legallyDisposes =>
      fact assertSource "Die Erfüllung beinhaltet die bezeichnete Verfügung" legallyDisposes
    | .undertaking =>
      if r.actuallyDisposedOfPreciselyThisRight == .yes then
        fact assertSource "Zuordnung einer bloßen Verpflichtung widerspricht dem Befund einer vorgenommenen Verfügung" .disputed
      else .bottom),
    .check "Geltendmachung betrifft das Recht des Gesamtguts und den anderen Ehegatten gegen den konkreten Dritten"
      (r.transaction.target == r.disposition.asset.id && r.claimant == c.other &&
        !c.community.marriage.contains r.defendant && !r.defendant.isEmpty && !r.action.isEmpty &&
        c.community.reviewedAt ≤ r.asOf && r.asOf ≤ c.community.agreement.contract.asOf),
    fact assertSource "Der Verwalter hat gerade über dieses zum Gesamtgut gehörende Recht verfügt"
      r.actuallyDisposedOfPreciselyThisRight,
    .deny (r.priorPermission.present r.transaction assertSource),
    fact assertSource "Der Akte zufolge wurde die Verfügung bis zur Prüfung auch nicht nachträglich genehmigt"
      r.noLaterApprovalThroughAssessment,
    fact assertSource "Das zugeordnete Gesamtgutsrecht und der Tatsachenvorgang, der den bezeichneten Dritten betrifft, sind identifiziert"
      r.defendantLinkedToDisputedRight]

def JudicialAssertion.rules (r : JudicialAssertion) : List (Branch String) :=
  let subject := r.transaction.id ++ " / " ++ r.action ++ " / " ++ r.defendant
  [emit "anderer-ehegatte-kann-gesamtgutsrecht-gegen-dritten-geltend-machen" subject
    "Der andere Ehegatte kann das zugeordnete Recht aus dem Gesamtgut gegen den Dritten gerichtlich geltend machen."
    [assertSource] r.allowed (some r.asOf),
   emit "verwalter-muss-am-gesamtgutsstreit-nicht-mitwirken" subject
    "Die bezeichnete gerichtliche Geltendmachung setzt die Mitwirkung des Gesamtgutsverwalters nicht voraus."
    [independentAssertionSource] r.allowed (some r.asOf)]

end GermanLegalLean.BGB.CommunitySoleApproval
