import GermanLegalLean.Statutes.BGB.PledgedClaimCollection

namespace GermanLegalLean.BGB.PledgedClaimTermination

open AvoidanceGrounds (Moment Observation)
open PledgesOnRightsEstablishment (RightPledgeKey RightPledgeAt)
open PledgedClaimNotice (ClaimRelationship)
open PledgedClaimCollection (Readiness AgreementStatus)

abbrev creditorSource := "bgb.1283.1.1.creditors-termination-needs-consent-only-if-pledgee-may-take-benefits"
abbrev debtorSource := "bgb.1283.2.1.debtors-termination-needs-both-creditor-and-pledgee"
abbrev pledgeeSource := "bgb.1283.3.1.pledgee-may-terminate-after-section-1228-paragraph-2"
abbrev debtorAfterSource := "bgb.1283.3.1.notice-to-pledgee-suffices-for-debtor-after-section-1228-paragraph-2"
abbrev agreementSource := "bgb.1284.1.cited-claim-pledge-rules-inapplicable-within-deviating-agreement"

private def premise (label : String) (value : Evidence) (refs : List String) : Guard := .fact label value refs
private def gap (label : String) (refs : List String) : Guard := premise label .unknown refs
private def tick (o : Observation) : Option Tick := o.when?.bind Moment.tick?
private def same (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a
private def ordered (x y : Observation) (accept : Moment → Moment → Bool) (label : String) (refs : List String) : Guard :=
  match x, y with
  | .occurred a, .occurred b => .check label (accept a b)
  | .disputed, _ | _, .disputed => premise label .disputed refs
  | .absent, _ | _, .absent => premise label .no refs
  | _, _ => gap label refs

private def matched (fits : Bool) (label : String) (refs : List String) : Guard :=
  if fits then .top else gap label refs

private def emit (id : String) (refs : List String) (subject result : String) (guard : Guard) (t : Option Tick := none) : Branch String :=
  ⟨id, refs.eraseDups, subject, result, guard, if guard.established then t else none⟩

structure TerminationContext where
  pledge : RightPledgeAt
  relation : ClaimRelationship
  readiness : Readiness
  deriving Repr

def TerminationContext.scope (c : TerminationContext) (refs : List String) : Guard := .all [c.pledge.guard refs,
  c.relation.qualified c.pledge.right refs,
  if c.pledge.holder == c.relation.creditor then
    gap "Kündigungsbefugnis bei Vereinigung von Forderungsgläubiger und Pfandgläubiger verlangt einen gesonderten Rechtsbefund" refs
  else .top]

private def TerminationContext.phase (c : TerminationContext) : Guard × Guard :=
  let r := c.readiness
  let refs := [debtorSource, pledgeeSource, debtorAfterSource]
  let bound := .all [matched (r.key == c.pledge.key) "Pfandreife betrifft genau dasselbe Forderungspfand" refs,
    ordered r.atTime c.pledge.right.time same "Zeitphase ist im geprüften Kündigungszeitpunkt festgestellt" refs]
  let before := Guard.all [bound, premise "Die Voraussetzungen des § 1228 Abs. 2 liegen beim geprüften Kündigungsvorgang noch nicht vor"
    r.hasNotReachedTheSection1228Paragraph2Conditions refs]
  let after := Guard.all [bound, match r.mature with
    | some m => m.qualifies c.pledge
    | none => gap "Eintritt der Voraussetzungen nach § 1228 Abs. 2 bei genau dieser Sicherungsforderung" refs]
  if before.established && after.established then
    let conflict := premise "Pfandreife im Kündigungszeitpunkt ist widersprüchlich festgestellt" .disputed refs
    (conflict, conflict)
  else if after.established then (.bottom, after)
  else if before.established then (before, .bottom)
  else (before, after)

inductive TerminatingParty where
  | creditor | debtor | pledgee | unknown | disputed
  deriving Repr

structure Termination where
  key : RightPledgeKey
  id : String
  who : String
  role : TerminatingParty
  declared : Observation
  roleHeldAtDeclaration : Evidence := .unknown
  phaseAtTheLegallyRelevantTime : Evidence := .unknown
  defaults : AgreementStatus := .unknown
  otherwiseProperTermination : Evidence := .unknown
  deriving Repr

private def Termination.base (d : Termination) (c : TerminationContext) (refs : List String) : Guard := .all [c.scope refs,
  matched (d.key == c.pledge.key) "Kündigung betrifft dieselbe verpfändete Forderung" refs,
  .check "Kündigung und handelnde Partei sind bezeichnet" (!d.id.isEmpty && !d.who.isEmpty),
  d.declared.seen c.pledge.right.asOf "Festgestellte Abgabe der Kündigungserklärung" refs,
  ordered d.declared c.pledge.right.time Moment.noLaterThan "Die Kündigung ist am rechtlich zugeordneten Bezugspunkt abgegeben" refs,
  premise "Rechtlich maßgeblicher Zeitpunkt für die geprüfte Kündigungsfrage ist bestimmt"
    d.phaseAtTheLegallyRelevantTime refs,
  match d.defaults with
  | .noDifferentAgreement legal => premise "Für diese konkrete Kündigungsfrage greift keine abweichende Abrede nach § 1284" legal refs
  | .differentAgreement name legal => .all [.check "Abweichende Abrede ist konkret bezeichnet" !name.isEmpty,
      .deny (premise "Abrede verdrängt diese Kündigungsregel im geprüften Umfang" legal refs),
      gap "Vollständiger Rechtsbefund zu einer abweichenden Kündigungsabrede" refs]
  | .unknown => gap "Etwaige Abrede über diese konkrete Kündigungsfrage" refs
  | .disputed => premise "§-1284-Abrede zur konkret geprüften Kündigung ist streitig" .disputed refs]

private def Termination.issuedBy (d : Termination) (c : TerminationContext) (wanted : TerminatingParty) (refs : List String) : Guard :=
  .all [premise "Die Person ist in der angegebenen Rolle zur Zeit der Abgabe der Kündigung rechtswirksam eingeordnet"
      d.roleHeldAtDeclaration refs,
    match d.role, wanted with
  | .creditor, .creditor => .check "Erklärende Person ist der konkret zugeordnete Forderungsgläubiger" (d.who == c.relation.creditor)
  | .debtor, .debtor => .check "Erklärende Person ist der konkret zugeordnete Forderungsschuldner" (d.who == c.relation.debtor)
  | .pledgee, .pledgee => .check "Erklärende Person ist der konkret zugeordnete Pfandgläubiger" (d.who == c.pledge.holder)
  | .unknown, _ => gap "Rolle der kündigenden Person" refs
  | .disputed, _ => premise "Rolle der kündigenden Person ist streitig" .disputed refs
  | _, _ => .bottom]

structure CreditorTerminationReview where
  key : RightPledgeKey
  termination : String
  atTime : Observation
  maturityOfPledgedClaimDependsOnTermination : Evidence := .unknown
  pledgeeMayTakeBenefitsAtTheExactTime : Evidence := .unknown
  deriving Repr

structure TerminationConsent where
  key : RightPledgeKey
  termination : String
  pledgee : String
  expressed : Observation
  attributableToPledgeeInThisCapacity : Evidence := .unknown
  legallyEffectiveForThisTermination : Evidence := .unknown
  deriving Repr

def creditorTerminationRules (c : TerminationContext) (d : Termination) (r : CreditorTerminationReview)
    (consent : Option TerminationConsent := none) : List (Branch String) :=
  let refs := [creditorSource]
  let base := .all [d.base c refs, d.issuedBy c .creditor refs,
    matched (r.key == c.pledge.key && r.termination == d.id) "Fälligkeit und Nutzungsbefugnis betreffen genau diese Kündigung" refs,
    ordered r.atTime c.pledge.right.time same "Fälligkeitsabhängigkeit und Nutzungsbefugnis sind am rechtlich maßgeblichen Zeitpunkt geprüft" refs,
    premise "Fälligkeit der verpfändeten Forderung hängt von der konkreten Kündigung ab"
      r.maturityOfPledgedClaimDependsOnTermination refs]
  let takesBenefits := premise "Der Pfandgläubiger ist bei dieser Kündigungsprüfung zur Nutzungsziehung berechtigt"
    r.pledgeeMayTakeBenefitsAtTheExactTime refs
  let permission := match consent with
    | none => gap "Wirksam erklärte Zustimmung des Pfandgläubigers zur konkreten Kündigung" refs
    | some s => .all [matched (s.key == c.pledge.key && s.termination == d.id && s.pledgee == c.pledge.holder)
        "Zustimmung betrifft dieselbe Kündigung und den zugeordneten Pfandgläubiger" refs,
      s.expressed.seen c.pledge.right.asOf "Festgestellte Zustimmung zur Kündigung" refs,
      premise "Zustimmung stammt vom Pfandgläubiger in der einschlägigen Rechtsposition" s.attributableToPledgeeInThisCapacity refs,
      premise "Zustimmung ist für diese konkrete Kündigung rechtlich und zeitlich wirksam" s.legallyEffectiveForThisTermination refs]
  [emit "1283-creditor-needs-consent-where-pledgee-may-draw-benefits" refs d.id
     "Für die Kündigung durch den Forderungsgläubiger ist die Zustimmung des zur Nutzungsziehung berechtigten Pfandgläubigers erforderlich."
     (.all [base, takesBenefits]) (tick d.declared),
   emit "1283-creditor-needs-no-consent-where-pledgee-lacks-benefits-right" refs d.id
     "Für die Kündigung durch den Forderungsgläubiger ist nach § 1283 Abs. 1 mangels Nutzungsbefugnis keine Zustimmung erforderlich."
     (.all [base, .deny takesBenefits]) (tick d.declared),
   emit "1283-creditor-termination-meets-the-identified-consent-requirements" refs d.id
     "Die konkrete Kündigung durch den Forderungsgläubiger genügt dem festgestellten Zustimmungstatbestand und den separat geprüften Kündigungsvoraussetzungen."
     (.all [base, .any [.deny takesBenefits, .all [takesBenefits, permission]],
       premise "Übrige Voraussetzungen der gerade geprüften Kündigung sind rechtlich festgestellt" d.otherwiseProperTermination refs])]

structure TerminationDelivery where
  key : RightPledgeKey
  termination : String
  addressee : String
  received : Observation
  legallySufficientReceiptOfThisTermination : Evidence := .unknown
  deriving Repr

private def TerminationDelivery.qualifies (s : TerminationDelivery) (c : TerminationContext)
    (d : Termination) (person : String) (refs : List String) : Guard := .all [
  matched (s.key == c.pledge.key && s.termination == d.id)
    "Empfangsbeleg betrifft gerade diese Kündigung derselben Forderung" refs,
  .check "Die konkret bezeichnete erforderliche Empfängerperson hat die Erklärung erhalten" (s.addressee == person),
  s.received.seen c.pledge.right.asOf "Nachgewiesener Empfang der konkreten Kündigung" refs,
  ordered d.declared s.received Moment.noLaterThan "Empfang gehört zu der tatsächlich erklärten Kündigung" refs,
  premise "Rechtlich erheblicher Zugang der genau bezeichneten Erklärung ist festgestellt" s.legallySufficientReceiptOfThisTermination refs]

structure DebtorDeliveries where
  creditor : Option TerminationDelivery := none
  pledgee : Option TerminationDelivery := none
  deriving Repr

private def lastDelivery (e : DebtorDeliveries) : Observation :=
  let ordinary : Option Observation := e.creditor.map TerminationDelivery.received
  let forSecurity : Option Observation := e.pledgee.map TerminationDelivery.received
  match ordinary, forSecurity with
  | some (Observation.occurred first), some (Observation.occurred second) => .occurred (if first.noLaterThan second then second else first)
  | some Observation.disputed, _ | _, some Observation.disputed => .disputed
  | _, _ => .unknown

def debtorTerminationRules (c : TerminationContext) (d : Termination) (e : DebtorDeliveries := {}) : List (Branch String) :=
  let (before, after) := c.phase
  let refs := [debtorSource, debtorAfterSource]
  let base := .all [d.base c refs, d.issuedBy c .debtor refs]
  let regular := .all [base, before]
  let exception := .all [base, after]
  let againstCreditor := match e.creditor with
    | some received => received.qualifies c d c.relation.creditor refs
    | none => gap "Rechtlich erheblicher Zugang beim Forderungsgläubiger" refs
  let againstPledgee := match e.pledgee with
    | some received => received.qualifies c d c.pledge.holder refs
    | none => gap "Rechtlich erheblicher Zugang beim Pfandgläubiger" refs
  let proper := premise "Die weiteren rechtlichen Voraussetzungen der Kündigung des Schuldners sind festgestellt"
    d.otherwiseProperTermination refs
  let latest := lastDelivery e
  let pledgedEffect := e.pledgee.map (·.received) |>.getD .unknown
  let both := .all [regular, againstCreditor, againstPledgee, proper,
    ordered latest c.pledge.right.time same "Pfandreife ist beim Zugang an den letzten erforderlichen Empfänger geprüft" refs]
  let sole := .all [exception, againstPledgee, proper,
    ordered pledgedEffect c.pledge.right.time same "Spätere Pfandreife ist beim maßgeblichen Zugang an den Pfandgläubiger geprüft" refs]
  [emit "1283-debtor-ordinary-notice-requires-both-recipients" [debtorSource] d.id
     "Vor Eintritt der nach § 1228 Abs. 2 geprüften Pfandreife ist die Kündigung des Schuldners gegenüber beiden Rechtsinhabern zu erklären."
     regular (tick d.declared),
   emit "1283-debtor-termination-reached-both-required-recipients" [debtorSource] d.id
     "Die Kündigung des Schuldners erfüllt die geprüften Anforderungen an die Erklärung gegenüber beiden Rechtsinhabern."
     both (tick latest),
   emit "1283-debtor-only-needs-to-notify-pledgee-after-maturity" [debtorAfterSource] d.id
     "Nach Eintritt der nach § 1228 Abs. 2 geprüften Pfandreife genügt die Erklärung der Schuldnerkündigung gegenüber dem Pfandgläubiger."
     exception (tick d.declared),
   emit "1283-debtor-termination-reached-the-sole-required-pledgee" [debtorAfterSource] d.id
     "Die Kündigung erfüllt die nach Pfandreife geltende Empfängeranforderung gegenüber dem Pfandgläubiger."
     sole (tick pledgedEffect),
   emit "1283-dual-recipient-requirement-is-displaced-in-the-established-later-phase" refs d.id
     "Im festgestellten späteren Abschnitt verdrängt § 1283 Abs. 3 für diese Kündigung das Erfordernis zweier Erklärungsempfänger."
     exception (tick d.declared)] ++
  if before.established || after.established then [] else
    [emit "1283-both-statutory-recipients-are-reached-even-with-phase-open" refs d.id
      "Die Kündigung hat beide gesetzlich bezeichneten Personen erreicht. Welche der beiden zeitabhängigen Empfängerregeln greift, bleibt offen."
      (.all [base, againstCreditor, againstPledgee, proper,
        ordered latest c.pledge.right.time same "Der Nachweis erfasst das Erreichen beider Empfänger im geprüften Zeitraum" refs]) (tick latest)]

def pledgeeTerminationRule (c : TerminationContext) (d : Termination) : Branch String :=
  let refs := [pledgeeSource]
  emit "1283-pledgee-has-own-termination-power-after-maturity" refs d.id
    "Der Pfandgläubiger kann im nach § 1228 Abs. 2 festgestellten Abschnitt die konkret bezeichnete Kündigung erklären."
    (.all [d.base c refs, d.issuedBy c .pledgee refs, c.phase.2,
      ordered d.declared c.pledge.right.time same "Die eigene Kündigungsberechtigung ist beim tatsächlichen Erklären geprüft" refs,
      premise "Sonstige Voraussetzungen der konkreten Kündigung durch den Pfandgläubiger sind geprüft" d.otherwiseProperTermination refs])
    (tick d.declared)

structure AgreedDeviation where
  pledge : RightPledgeKey
  id : String
  creditor : String
  pledgee : String
  concluded : Observation
  legallyAgreedByTheseParties : Evidence := .unknown
  deriving Repr

structure DeviationQuestion where
  pledge : RightPledgeKey
  agreement : String
  sectionNumber : Nat
  issue : String
  atTime : Observation
  preciselyCoveredInThisExtent : Evidence := .unknown
  deriving Repr

def AgreedDeviation.displaces (a : AgreedDeviation) (c : TerminationContext) (q : DeviationQuestion) : Guard :=
  let refs := [agreementSource]
  .all [c.scope refs,
    matched (a.pledge == c.pledge.key && q.pledge == c.pledge.key && a.id == q.agreement &&
      a.creditor == c.relation.creditor && a.pledgee == c.pledge.holder)
      "Abrede und gesetzliche Frage betreffen dieselbe Forderung und die beiden Rechtsinhaber" refs,
    .check "Die abweichende Vertragsregel und die konkrete Frage aus §§ 1281–1283 sind bezeichnet"
      (!a.id.isEmpty && !q.issue.isEmpty && 1281 ≤ q.sectionNumber && q.sectionNumber ≤ 1283),
    a.concluded.seen c.pledge.right.asOf "Festgestellte Vereinbarung der beiden Rechtsinhaber" refs,
    ordered a.concluded q.atTime Moment.noLaterThan "Abrede gilt schon am zugeordneten Bezugspunkt" refs,
    ordered q.atTime c.pledge.right.time same "Sonderabrede und gesetzliche Frage sind zum selben Bezugszeitpunkt geprüft" refs,
    premise "Pfandgläubiger und Forderungsgläubiger haben die konkret bezeichnete Abrede rechtlich wirksam getroffen"
      a.legallyAgreedByTheseParties refs,
    premise "Die Abrede regelt im genau bezeichneten Umfang die geprüfte gesetzliche Frage abweichend"
      q.preciselyCoveredInThisExtent refs]

def deviationRule (a : AgreedDeviation) (c : TerminationContext) (q : DeviationQuestion) : Branch String :=
  emit "1284-particular-claim-pledge-rule-displaced-within-agreement" [agreementSource] q.issue
    s!"§ {q.sectionNumber} gilt für die bezeichnete Frage im Umfang der rechtlich geprüften abweichenden Vereinbarung nicht."
    (a.displaces c q) (tick q.atTime)

namespace Examples

open PledgeEnding.Examples (date atDate)
open PledgedClaimCollection.Examples (immature mature earlyTime lateTime)

def early : TerminationContext := ⟨immature.pledge, immature.relationship, immature.readiness⟩
def late : TerminationContext := ⟨mature.pledge, mature.relationship, mature.readiness⟩
def debtorNotice : Termination :=
  ⟨early.pledge.key, "Kündigung K7", early.relation.debtor, .debtor, atDate 6 1, .yes, .yes, .noDifferentAgreement .yes, .yes⟩
def onTheOrdinaryCreditor : TerminationDelivery := ⟨early.pledge.key, debtorNotice.id, early.relation.creditor, atDate 6 4, .yes⟩
def onThePledgee : TerminationDelivery := ⟨early.pledge.key, debtorNotice.id, early.pledge.holder, earlyTime, .yes⟩
def onTheLatePledgee : TerminationDelivery := {onThePledgee with received := lateTime}

def creditorNotice : Termination :=
  {debtorNotice with id := "Kündigung der Forderungsgläubigerin", who := early.relation.creditor, role := .creditor, declared := earlyTime}

def uses : CreditorTerminationReview := ⟨early.pledge.key, creditorNotice.id, earlyTime, .yes, .yes⟩
def consent : TerminationConsent := ⟨early.pledge.key, creditorNotice.id, early.pledge.holder, atDate 6 4, .yes, .yes⟩

def pledgeeNotice : Termination :=
  {debtorNotice with id := "Kündigung des Pfandgläubigers", who := late.pledge.holder, role := .pledgee, declared := lateTime}

def contractual : AgreedDeviation :=
  ⟨early.pledge.key, "Kündigungsabrede G8", early.relation.creditor, early.pledge.holder, atDate 6 2, .yes⟩
def addressedQuestion : DeviationQuestion :=
  ⟨early.pledge.key, contractual.id, 1283, "Empfänger der Kündigung K7 durch den Schuldner", earlyTime, .yes⟩

private def status (rows : List (Branch String)) (id : String) (polarity : Bool := true) : Bool :=
  (rows.find? (·.id == id)).any (fun b => b.guard.established polarity)

private abbrev openGuard (g : Guard) : Prop := g.established = false ∧ g.established false = false

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

theorem creditors_consent_depends_on_actual_benefits_right_and_termination_basis :
    let required := "1283-creditor-needs-consent-where-pledgee-may-draw-benefits"
    let no := "1283-creditor-needs-no-consent-where-pledgee-lacks-benefits-right"
    let effective := "1283-creditor-termination-meets-the-identified-consent-requirements"
    let denied := {uses with pledgeeMayTakeBenefitsAtTheExactTime := .no}
    let openUse := {uses with pledgeeMayTakeBenefitsAtTheExactTime := .unknown}
    let noBasis := {uses with maturityOfPledgedClaimDependsOnTermination := .no}
    status (creditorTerminationRules early creditorNotice uses) required = true ∧
    status (creditorTerminationRules early creditorNotice uses (some consent)) effective = true ∧
    status (creditorTerminationRules early creditorNotice uses) effective = false ∧
    status (creditorTerminationRules early creditorNotice uses) effective false = false ∧
    status (creditorTerminationRules early creditorNotice denied) no = true ∧
    status (creditorTerminationRules early creditorNotice denied) effective = true ∧
    status (creditorTerminationRules early creditorNotice openUse) no = false ∧
    status (creditorTerminationRules early creditorNotice openUse) no false = false ∧
    status (creditorTerminationRules early creditorNotice noBasis) required false = true := by decide

theorem later_effective_receipt_uses_its_own_phase_and_only_needs_the_pledgee :
    let joint := "1283-debtor-termination-reached-both-required-recipients"
    let solo := "1283-debtor-termination-reached-the-sole-required-pledgee"
    let displaced := "1283-dual-recipient-requirement-is-displaced-in-the-established-later-phase"
    let receivedWithUnknownPhase := "1283-both-statutory-recipients-are-reached-even-with-phase-open"
    let earlyJoint := debtorTerminationRules early debtorNotice ⟨some onTheOrdinaryCreditor, some onThePledgee⟩
    let earlySingle := debtorTerminationRules early debtorNotice ⟨none, some onThePledgee⟩
    let lateSingle := debtorTerminationRules late debtorNotice ⟨none, some onTheLatePledgee⟩
    let staleReceipt := debtorTerminationRules late debtorNotice ⟨none, some onThePledgee⟩
    let unresolved := {early with readiness := {early.readiness with hasNotReachedTheSection1228Paragraph2Conditions := .unknown}}
    status earlyJoint joint = true ∧ (earlyJoint.find? (·.id == joint)).bind Branch.eventAt = tick earlyTime ∧
    status earlySingle joint = false ∧ status earlySingle joint false = false ∧
    status lateSingle solo = true ∧ status lateSingle displaced = true ∧
    status staleReceipt solo false = true ∧
    status (debtorTerminationRules unresolved debtorNotice ⟨some onTheOrdinaryCreditor, some onThePledgee⟩) receivedWithUnknownPhase = true := by decide

theorem separate_pledgee_termination_power_requires_authority_at_declaration :
    let before := {pledgeeNotice with declared := earlyTime}
    let stillLaterEvidence := pledgeeTerminationRule late before
    (pledgeeTerminationRule late pledgeeNotice).supported = true ∧
    (pledgeeTerminationRule early before).guard.established false = true ∧ stillLaterEvidence.guard.established false = true := by decide

theorem contractual_deviation_requires_the_right_two_parties_and_exact_scope :
    let outsideRules := {addressedQuestion with sectionNumber := 1285}
    let missingScope := {addressedQuestion with preciselyCoveredInThisExtent := .unknown}
    let foreign := {contractual with creditor := "Fremde Inhaberin"}
    let notYetAgreed := {contractual with concluded := atDate 6 7}
    (deviationRule contractual early addressedQuestion).supported = true ∧
    (deviationRule contractual early outsideRules).guard.established false = true ∧
    openGuard (deviationRule contractual early missingScope).guard ∧
    openGuard (deviationRule foreign early addressedQuestion).guard ∧
    (deviationRule notYetAgreed early addressedQuestion).guard.established false = true := by decide

private def demo (id description : String) (rows : List (Branch String)) : PackageCase :=
  ⟨"TC-" ++ id, description, rows, (date 8 25).tick?, [], []⟩

def cases : List PackageCase := [
  demo "1283-CREDITOR-NEEDS-CONSENT-FOR-USES-RIGHT"
    "Die Fälligkeit der verpfändeten Forderung hängt von der Kündigung durch ihre Inhaberin ab. Der Pfandgläubiger ist zur Nutzungsziehung berechtigt. Er stimmt der konkreten Kündigung rechtlich wirksam zu."
    (creditorTerminationRules early creditorNotice uses (some consent)),
  demo "1283-CREDITOR-MAY-TERMINATE-WITHOUT-CONSENT"
    "Die verpfändete Forderung wird durch Kündigung fällig. Der Pfandgläubiger ist nachweislich nicht zur Nutzungsziehung berechtigt."
    (creditorTerminationRules early creditorNotice {uses with pledgeeMayTakeBenefitsAtTheExactTime := .no}),
  demo "1283-PLEDGEES-USES-RIGHT-OPEN"
    "Die Fälligkeit ist kündigungsabhängig. Ob dem Pfandgläubiger in diesem Fall Nutzungsziehung zusteht, ist unklar."
    (creditorTerminationRules early creditorNotice {uses with pledgeeMayTakeBenefitsAtTheExactTime := .unknown}),
  demo "1283-DEBTOR-NOTIFIES-BOTH-BEFORE-MATURITY"
    "Vor Pfandreife erreicht die Kündigung zunächst die Forderungsgläubigerin und sodann den Pfandgläubiger. Am letzten Zugang sind weiterhin beide Empfänger erforderlich."
    (debtorTerminationRules early debtorNotice ⟨some onTheOrdinaryCreditor, some onThePledgee⟩),
  demo "1283-ONLY-PLEDGEE-RECEIPT-BEFORE-MATURITY"
    "Vor Pfandreife ist nur der Zugang beim Pfandgläubiger belegt. Zum Zugang bei der Forderungsgläubigerin fehlt jede Feststellung."
    (debtorTerminationRules early debtorNotice ⟨none, some onThePledgee⟩),
  demo "1283-DECLARATION-EARLY-RECEIPT-LATE"
    "Die Kündigungserklärung wird am 1. Juni abgegeben. Zum rechtlich erheblichen Zugang beim Pfandgläubiger am 13. Juni ist Pfandreife der konkret gesicherten Forderung eingetreten."
    (debtorTerminationRules late debtorNotice ⟨none, some onTheLatePledgee⟩),
  demo "1283-STALE-RECEIPT-CANNOT-USE-LATER-PFANDREIFE"
    "Die Akte weist den Zugang der Kündigung beim Pfandgläubiger am 6. Juni aus. Die aktuelle Pfandreife ist dagegen erst am späteren Stichtag nachgewiesen."
    (debtorTerminationRules late debtorNotice ⟨none, some onThePledgee⟩),
  demo "1283-PLEDGEE-TERMINATES-AFTER-MATURITY"
    "Pfandreife ist für den Zeitpunkt belegt, in dem der Pfandgläubiger sein eigenes Kündigungsrecht ausübt."
    [pledgeeTerminationRule late pledgeeNotice],
  demo "1283-PLEDGEE-BEFORE-MATURITY-LACKS-POWER"
    "Der Pfandgläubiger erklärt die Kündigung vor dem Eintritt der maßgeblichen Pfandreife."
    [pledgeeTerminationRule early {pledgeeNotice with declared := earlyTime}],
  demo "1284-CONTRACT-REACHES-IDENTIFIED-STATUTORY-QUESTION"
    "Pfandgläubiger und Forderungsgläubigerin vereinbaren eine eigene Regelung für die genau bezeichnete Empfängerfrage zu § 1283."
    [deviationRule contractual early addressedQuestion],
  demo "1284-DEVIATION-SCOPE-OPEN"
    "Die Abrede ist konkret bezeichnet. Ob sie gerade die fragliche Empfängerfrage verdrängt, ist rechtlich noch offen."
    [deviationRule contractual early {addressedQuestion with preciselyCoveredInThisExtent := .unknown}],
  demo "1284-NUMERICAL-RANGE-LIMIT"
    "Die geprüfte Abrede ist in der konkreten Frage auf eine Vorschrift außerhalb der §§ 1281 bis 1283 bezogen."
    [deviationRule contractual early {addressedQuestion with sectionNumber := 1285}]]

end Examples

def package : Package := ⟨"pledged-claim-termination", "Kündigung verpfändeter Forderungen und abweichende Abreden §§ 1283–1284 BGB", Examples.cases⟩

end GermanLegalLean.BGB.PledgedClaimTermination
