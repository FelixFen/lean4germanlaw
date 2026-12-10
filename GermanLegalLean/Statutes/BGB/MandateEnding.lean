import GermanLegalLean.Statutes.BGB.MandatePerformance

namespace GermanLegalLean.BGB.MandateEnding

open MandatePerformance
open PerformanceBreach (Record)

abbrev revocationSource := "bgb.671.1.1.principal-may-revoke-at-any-time"
abbrev terminationSource := "bgb.671.1.1.agent-may-terminate-at-any-time"
abbrev timingSource := "bgb.671.2.1.manner-allows-other-provision"
abbrev timingExceptionSource := "bgb.671.2.1.important-ground-for-untimely-termination"
abbrev untimelyDamageSource := "bgb.671.2.2.damage-from-untimely-termination"
abbrev waiverSource := "bgb.671.3.1.important-ground-overrides-waiver"
abbrev principalDefaultSource := "bgb.672.1.continues-by-default-after-principal-change"
abbrev principalEmergencySource := "bgb.672.2.agent-continues-in-emergency"
abbrev principalFictionSource := "bgb.672.2.fiction-only-for-emergency-continuation"
abbrev agentDefaultSource := "bgb.673.1.ends-by-default-upon-agents-death"
abbrev deathNoticeSource := "bgb.673.2.heir-gives-prompt-death-notice"
abbrev heirEmergencySource := "bgb.673.2.heir-continues-in-emergency"
abbrev heirFictionSource := "bgb.673.2.fiction-only-for-heirs-emergency-continuation"
abbrev ignoranceSource := "bgb.674.1.limited-continuation-until-awareness-or-duty-to-know"

inductive ExitKind where
  | principalRevocation | agentTermination
  deriving BEq, Repr

structure ExitPower where
  ref : Ref
  kind : ExitKind
  actor : String
  atTime : Tick
  activeAtReview : Evidence := .unknown
  agentWaivedOrdinaryTermination : Evidence := .unknown
  importantGroundForTermination : Evidence := .unknown
  deriving Repr

def ExitPower.scope (p : ExitPower) (m : Mandate) (kind : ExitKind) (source : String) : Guard :=
  let holder := if kind == .principalRevocation then m.ref.principal else m.ref.agent
  .all [m.scopedAt p.atTime source,
    .check "Auftrag und Berechtigter sind für diese Beendigungsart bestimmt"
      (p.ref == m.ref && p.kind == kind && p.actor == holder),
    fact source "Der konkrete Auftrag besteht für die Prüfung der Beendigungsbefugnis" p.activeAtReview]

def ExitPower.mayRevoke (p : ExitPower) (m : Mandate) : Guard := p.scope m .principalRevocation revocationSource

def ExitPower.mayTerminateDespiteWaiver (p : ExitPower) (m : Mandate) : Guard := .all [
  p.scope m .agentTermination waiverSource,
  fact waiverSource "Der Beauftragte hat auf sein ordentliches Kündigungsrecht verzichtet"
    p.agentWaivedOrdinaryTermination,
  fact waiverSource "Für diese Kündigung besteht ein wichtiger Grund" p.importantGroundForTermination]

def ExitPower.mayTerminate (p : ExitPower) (m : Mandate) : Guard := .any [
  .all [p.scope m .agentTermination terminationSource,
    .deny (fact terminationSource "Der Beauftragte hat auf sein ordentliches Kündigungsrecht verzichtet"
      p.agentWaivedOrdinaryTermination)],
  .all [p.scope m .agentTermination waiverSource,
    fact waiverSource "Für diese Kündigung besteht ein wichtiger Grund" p.importantGroundForTermination]]

structure ExitNotice where
  kind : ExitKind
  declaration : Message
  activeImmediatelyBefore : Evidence := .unknown
  /-- Access and content are checked by `Message.bound`. This premise covers capacity,
      representation and any independently applicable requirements for the declaration itself. -/
  otherDeclarationRequirements : Evidence := .unknown
  agentWaivedOrdinaryTermination : Evidence := .unknown
  importantGroundForTermination : Evidence := .unknown
  principalCanMakeOtherArrangements : Evidence := .unknown
  importantGroundForThisTiming : Evidence := .unknown
  deriving Repr

def ExitNotice.atTime (n : ExitNotice) : Tick := n.declaration.point.event.atTime

def ExitNotice.power (n : ExitNotice) : ExitPower :=
  ⟨n.declaration.point.ref,n.kind,n.declaration.sender,n.atTime,n.activeImmediatelyBefore,
    n.agentWaivedOrdinaryTermination,n.importantGroundForTermination⟩

def ExitNotice.scope (n : ExitNotice) (m : Mandate) (kind : ExitKind) (source : String) : Guard :=
  let (sender, recipient) := match kind with
    | .principalRevocation => (m.ref.principal,m.ref.agent)
    | .agentTermination => (m.ref.agent,m.ref.principal)
  .all [.check "Die Erklärung hat die geprüfte Art der Vertragsbeendigung" (n.kind == kind),
    n.declaration.bound m.ref m.asOf sender recipient m.ref.id source
      "Die bezeichnete Beendigungserklärung ist dem anderen Teil rechtlich maßgeblich zugegangen",
    distinctEvents m.offer.request.point.event n.declaration.point.event source,
    distinctEvents m.acceptance.point.event n.declaration.point.event source,
    fact source "Geschäftsfähigkeit, Vertretung und sonstige Anforderungen an die Erklärung sind geklärt"
      n.otherDeclarationRequirements]

def ExitNotice.revokes (n : ExitNotice) (m : Mandate) : Guard := .all [
  n.power.mayRevoke m,n.scope m .principalRevocation revocationSource]

def ExitNotice.terminatesDespiteWaiver (n : ExitNotice) (m : Mandate) : Guard := .all [
  n.power.mayTerminateDespiteWaiver m,n.scope m .agentTermination waiverSource]

def ExitNotice.terminates (n : ExitNotice) (m : Mandate) : Guard := .all [
  n.power.mayTerminate m,n.scope m .agentTermination terminationSource]

def ExitNotice.permitsManner (n : ExitNotice) (m : Mandate) : Guard := .all [n.terminates m,.any [
  fact timingSource "Diese Art der Kündigung erlaubt dem Auftraggeber anderweitige Fürsorge"
    n.principalCanMakeOtherArrangements,
  fact timingExceptionSource "Ein wichtiger Grund trägt gerade die Kündigung zur Unzeit" n.importantGroundForThisTiming]]

def ExitNotice.justificationForUntimeliness (n : ExitNotice) (m : Mandate) : Guard := .all [
  n.terminates m,
  .deny (fact timingSource "Diese Art der Kündigung erlaubt dem Auftraggeber anderweitige Fürsorge"
    n.principalCanMakeOtherArrangements),
  fact timingExceptionSource "Ein wichtiger Grund trägt gerade die Kündigung zur Unzeit" n.importantGroundForThisTiming]

structure ExitDamage where
  harm : Point
  harmTo : String
  relatesToExit : String
  harmFromUntimeliness : Evidence := .unknown
  deriving Repr

def ExitDamage.owed (d : ExitDamage) (n : ExitNotice) (m : Mandate) : Guard := .all [
  n.terminates m,
  .deny (fact untimelyDamageSource "Diese Art der Kündigung erlaubt dem Auftraggeber anderweitige Fürsorge"
    n.principalCanMakeOtherArrangements),
  .deny (fact untimelyDamageSource "Ein wichtiger Grund trägt gerade die Kündigung zur Unzeit"
    n.importantGroundForThisTiming),
  d.harm.bound m.ref m.asOf untimelyDamageSource "Der bezeichnete Schaden ist eingetreten",
  distinctEvents n.declaration.point.event d.harm.event untimelyDamageSource,
  .check "Schaden, Auftraggeber, Kündigung und zeitliche Abfolge stimmen überein"
    (d.harmTo == m.ref.principal && d.relatesToExit == n.declaration.point.event.name &&
      n.atTime ≤ d.harm.event.atTime),
  fact untimelyDamageSource "Der Schaden beruht gerade auf der unzeitigen Kündigung" d.harmFromUntimeliness]

inductive ChangeKind where
  | principalDeath | principalIncapacity | agentDeath
  deriving BEq, Repr

inductive Construction where
  | specifiedEnd | specifiedContinuation | residualDoubt | unknown | disputed
  deriving Repr

def Construction.doubt (c : Construction) (source : String) : Guard :=
  fact source "Bei ausgelegtem Auftrag bleibt ein rechtlicher Zweifelsfall" (match c with
  | .residualDoubt => .yes
  | .specifiedEnd | .specifiedContinuation => .no
  | .unknown => .unknown
  | .disputed => .disputed)

def Construction.ends (c : Construction) (agentDeath : Bool) (source : String) : Guard :=
  fact source "Für diesen Personenwechsel ist Erlöschen durch Auslegung oder Zweifelsregel gestützt" (match c with
  | .specifiedEnd => .yes
  | .specifiedContinuation => .no
  | .residualDoubt => if agentDeath then .yes else .no
  | .unknown => .unknown
  | .disputed => .disputed)

structure PersonalChange where
  point : Point
  who : String
  kind : ChangeKind
  natureEstablished : Evidence := .unknown
  activeImmediatelyBefore : Evidence := .unknown
  construction : Construction := .unknown
  deriving Repr

def PersonalChange.atTime (c : PersonalChange) : Tick := c.point.event.atTime

def PersonalChange.scope (c : PersonalChange) (m : Mandate) (source : String) : Guard :=
  let (person, label) := match c.kind with
    | .principalDeath => (m.ref.principal,"Tod des Auftraggebers")
    | .principalIncapacity => (m.ref.principal,"Eintritt der Geschäftsunfähigkeit des Auftraggebers")
    | .agentDeath => (m.ref.agent,"Tod des Beauftragten")
  .all [m.scopedAt c.atTime source,c.point.bound m.ref m.asOf source label,
    distinctEvents m.offer.request.point.event c.point.event source,
    distinctEvents m.acceptance.point.event c.point.event source,
    .check "Personenänderung betrifft die hierfür bezeichnete Partei" (c.who == person),
    fact source (label ++ " ist tatsächlich und rechtlich für diesen Zeitpunkt festgestellt") c.natureEstablished,
    fact source "Der Auftrag bestand unmittelbar vor dieser Personenänderung" c.activeImmediatelyBefore]

def PersonalChange.continuesByDefault (c : PersonalChange) (m : Mandate) : Guard := .all [
  c.scope m principalDefaultSource,
  .check "Die Personenänderung betrifft den Auftraggeber" (c.kind != .agentDeath),
  c.construction.doubt principalDefaultSource]

def PersonalChange.endsByDefault (c : PersonalChange) (m : Mandate) : Guard := .all [
  c.scope m agentDefaultSource,
  .check "Die Personenänderung ist der Tod des Beauftragten" (c.kind == .agentDeath),
  c.construction.doubt agentDefaultSource]

def PersonalChange.ended (c : PersonalChange) (m : Mandate) : Guard :=
  let source := if c.kind == .agentDeath then agentDefaultSource else principalDefaultSource
  .all [c.scope m source,c.construction.ends (c.kind == .agentDeath) source]

def PersonalChange.continues (c : PersonalChange) (m : Mandate) : Guard :=
  let source := if c.kind == .agentDeath then agentDefaultSource else principalDefaultSource
  .all [c.scope m source,.deny (c.construction.ends (c.kind == .agentDeath) source)]

structure OtherExpiration where
  point : Point
  cause : String
  activeImmediatelyBefore : Evidence := .unknown
  endsForOtherCause : Evidence := .unknown
  deriving Repr

def OtherExpiration.ended (e : OtherExpiration) (m : Mandate) : Guard := .all [
  m.scopedAt e.point.event.atTime ignoranceSource,
  e.point.bound m.ref m.asOf ignoranceSource "Der bezeichnete sonstige Erlöschensvorgang ist belegt",
  distinctEvents m.offer.request.point.event e.point.event ignoranceSource,
  distinctEvents m.acceptance.point.event e.point.event ignoranceSource,
  .check "Der vom Widerruf und von den übrigen geregelten Fällen verschiedene Auslöser ist bezeichnet"
    !e.cause.isEmpty,
  fact ignoranceSource "Der Auftrag bestand unmittelbar vor dem Auslöser" e.activeImmediatelyBefore,
  fact ignoranceSource "Der Auftrag erlosch aus dem rechtlich geprüften anderen Grund"
    e.endsForOtherCause]

inductive Expiration where
  | notice (n : ExitNotice)
  | change (c : PersonalChange)
  | other (e : OtherExpiration)
  deriving Repr

def Expiration.point : Expiration → Point
  | .notice n => n.declaration.point
  | .change c => c.point
  | .other e => e.point

def Expiration.ended (e : Expiration) (m : Mandate) : Guard :=
  match e with
  | .notice n => match n.kind with
    | .principalRevocation => n.revokes m
    | .agentTermination => n.terminates m
  | .change c => c.ended m
  | .other o => o.ended m

def Expiration.isRevocation : Expiration → Bool
  | .notice n => n.kind == .principalRevocation
  | _ => false

structure Heir where
  person : String
  relatedChange : String
  authorizedHeirOfThisAgent : Evidence := .unknown
  deriving Repr

def Heir.bound (h : Heir) (c : PersonalChange) (m : Mandate) (source : String) : Guard := .all [
  .check "Person und Todesereignis sind genau diesem Erbfall zugeordnet"
    (c.kind == .agentDeath && !h.person.isEmpty && h.person != m.ref.agent && h.relatedChange == c.point.event.name),
  fact source "Diese Person ist hinsichtlich des konkreten Auftrags rechtlich Erbe des Beauftragten"
    h.authorizedHeirOfThisAgent]

structure DeathNoticeReview where
  heir : Heir
  change : PersonalChange
  supplied : Record Message := {}
  withoutCulpableDelay : Evidence := .unknown
  deriving Repr

def DeathNoticeReview.owed (n : DeathNoticeReview) (m : Mandate) : Guard := .all [
  n.change.ended m,n.heir.bound n.change m deathNoticeSource]

def DeathNoticeReview.suppliedPromptly (n : DeathNoticeReview) (m : Mandate) : Guard := .all [
  n.owed m,
  n.supplied.guard "Unverzügliche Anzeige dieses Todes" [deathNoticeSource] fun notice => .all [
    notice.bound m.ref m.asOf n.heir.person m.ref.principal n.change.point.event.name deathNoticeSource
      "Todesanzeige des Erben ist an den Auftraggeber gelangt",
    distinctEvents n.change.point.event notice.point.event deathNoticeSource,
    .check "Die Anzeige folgt auf den bezeichneten Todesfall"
      (n.change.atTime ≤ notice.point.event.atTime),
    fact deathNoticeSource "Die belegte Anzeige geschah in diesem Fall ohne schuldhaftes Zögern"
      n.withoutCulpableDelay]]

inductive CareAvailability where
  | firstPossible (atTime : Tick)
  | noneThrough (atTime : Tick)
  | unknown | disputed
  deriving Repr

def CareAvailability.outstanding (a : CareAvailability) (since time asOf : Tick) (source eligible : String) : Guard :=
  match a with
  | .firstPossible first =>
    if first < since then
      fact source s!"Fürsorgemöglichkeit für {eligible} ist vor dem auslösenden Erlöschen datiert" .disputed
    else if first ≤ asOf then
      .check s!"Erste anderweitige Fürsorgemöglichkeit für {eligible} bei t={first}, geprüft bei t={time}" (time < first)
    else gap source s!"Fürsorge durch {eligible} ist bei der Bewertung noch zukünftig"
  | .noneThrough through =>
    if time ≤ through && through ≤ asOf then
      fact source s!"Bis t={through} bestand keine anderweitige Fürsorgemöglichkeit für {eligible}" .yes
    else gap source s!"Anderweitige Fürsorgemöglichkeit für {eligible} im ausgewerteten Zeitraum ungeklärt"
  | .unknown => gap source s!"Anderweitige Fürsorgemöglichkeit für {eligible} zum Prüfzeitpunkt ungeklärt"
  | .disputed => fact source s!"Anderweitige Fürsorgemöglichkeit für {eligible} ist streitig" .disputed

inductive EmergencyActor where
  | agent (person : String)
  | heir (h : Heir)
  deriving Repr

inductive CareResponsible where
  | heirsOrStatutoryRepresentatives | principal
  deriving BEq, Repr

structure ReplacementCare where
  changeId : String
  act : String
  responsible : CareResponsible
  /-- First possible provision by someone from the legally responsible group, or positive
      knowledge that nobody from the group could provide it through the given time. -/
  availability : CareAvailability := .unknown
  deriving Repr

structure EmergencyReview where
  change : PersonalChange
  actor : EmergencyActor
  ref : Ref
  act : String
  reviewedAt : Tick
  neededManagementOfThisBusiness : Evidence := .unknown
  delayDangerous : Evidence := .unknown
  alternativeCare : ReplacementCare
  deriving Repr

def EmergencyReview.provisionOutstanding (r : EmergencyReview) (m : Mandate) (source : String) : Guard :=
  let (role, label) := if r.change.kind == .agentDeath then (CareResponsible.principal,"den Auftraggeber")
    else (.heirsOrStatutoryRepresentatives,"Erben oder gesetzliche Vertreter des Auftraggebers")
  let care := r.alternativeCare
  if care.changeId == r.change.point.event.name && care.act == r.act && care.responsible == role then
    care.availability.outstanding r.change.atTime r.reviewedAt m.asOf source label
  else gap source "Die Feststellung zur Fürsorgemöglichkeit ist diesem Ereignis, dieser Maßnahme und der zuständigen Personengruppe zuzuordnen"

def EmergencyReview.owed (r : EmergencyReview) (m : Mandate) : Guard :=
  let source := if r.change.kind == .agentDeath then heirEmergencySource else principalEmergencySource
  .all [r.change.ended m,m.scopedAt r.reviewedAt source,
    .check "Die konkrete Fortsetzungsmaßnahme gehört zum erloschenen Auftrag und zur Zeit seit dem Erlöschen"
      (r.ref == m.ref && !r.act.isEmpty && r.change.atTime ≤ r.reviewedAt),
    match r.actor with
    | .agent person => .check "Bei Personenänderung des Auftraggebers handelt der Beauftragte"
      (r.change.kind != .agentDeath && person == m.ref.agent)
    | .heir h => h.bound r.change m source,
    fact source "Die Fortsetzung betrifft genau die Besorgung des übertragenen Geschäfts"
      r.neededManagementOfThisBusiness,
    fact source "Mit dem Aufschub gerade dieser Maßnahme ist Gefahr verbunden" r.delayDangerous,
    r.provisionOutstanding m source]

def EmergencyReview.fictionApplies (r : EmergencyReview) (m : Mandate) (act : String) : Guard := .all [
  r.owed m,.check "Fortbestehensfiktion und konkrete Notgeschäftsmaßnahme haben denselben Umfang" (r.act == act)]

inductive Awareness where
  | firstAt (atTime : Tick)
  | absentThrough (atTime : Tick)
  | unknown | disputed
  deriving Repr

def Awareness.absentAt (a : Awareness) (expiry time asOf : Tick) (source label : String) : Guard :=
  match a with
  | .firstAt first =>
    if first < expiry then fact source (label ++ " ist vor Eintritt des konkreten Erlöschens datiert") .disputed
    else if first ≤ asOf then .check s!"{label} beginnt bei t={first}, geprüft bei t={time}" (time < first)
    else gap source (label ++ " ist erst für einen künftigen Zeitpunkt angegeben")
  | .absentThrough through =>
    if time ≤ through && through ≤ asOf then fact source s!"{label} ist bis t={through} ausdrücklich verneint" .yes
    else gap source (label ++ " im ausgewerteten Zeitraum ungeklärt")
  | .unknown => gap source (label ++ " ungeklärt")
  | .disputed => fact source (label ++ " streitig") .disputed

structure FavorableContinuation where
  expiry : Expiration
  ref : Ref
  beneficiary : String
  inquiry : String
  atTime : Tick
  operatesInFavorOfThisAgent : Evidence := .unknown
  knowledgeOfExpiry : String
  actualKnowledge : Awareness := .unknown
  hadToKnow : Awareness := .unknown
  deriving Repr

def FavorableContinuation.knowledgeAbsent (f : FavorableContinuation) (m : Mandate) : Guard :=
  let event := f.expiry.point.event
  if f.knowledgeOfExpiry != event.name then
    gap ignoranceSource "Die Kenntnisfeststellungen sind dem konkreten Erlöschensereignis zuzuordnen"
  else .all [f.actualKnowledge.absentAt event.atTime f.atTime m.asOf ignoranceSource
      "Kenntnis des Beauftragten vom konkreten Erlöschen",
    f.hadToKnow.absentAt event.atTime f.atTime m.asOf ignoranceSource
      "Kennenmüssen des Beauftragten hinsichtlich des konkreten Erlöschens"]

def FavorableContinuation.applies (f : FavorableContinuation) (m : Mandate) : Guard := .all [
  f.expiry.ended m,m.scopedAt f.atTime ignoranceSource,
  .check "Der tatsächlich geprüfte Erlöschensgrund ist kein Widerruf" (!f.expiry.isRevocation),
  .check "Zeit, Untersuchungsgegenstand und begünstigte Partei passen genau zu diesem erloschenen Auftrag"
    (f.ref == m.ref && f.beneficiary == m.ref.agent && !f.inquiry.isEmpty && f.expiry.point.event.atTime ≤ f.atTime),
  fact ignoranceSource "Das geprüfte Fortbestehen wirkt hier zugunsten dieses Beauftragten"
    f.operatesInFavorOfThisAgent,
  f.knowledgeAbsent m]

theorem favorable_continuation_excludes_revocation (f : FavorableContinuation) (m : Mandate)
    (isRevocation : f.expiry.isRevocation = true) : (f.applies m).Holds false := by
  have check := (Guard.established_iff (f.applies m) false).mp
  apply check
  simp [FavorableContinuation.applies, Guard.all, Guard.check, Guard.established, isRevocation]

end GermanLegalLean.BGB.MandateEnding
