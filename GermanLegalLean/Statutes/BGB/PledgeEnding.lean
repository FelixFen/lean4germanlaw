import GermanLegalLean.Statutes.BGB.PledgeReturnAndClaims
import GermanLegalLean.Statutes.BGB.PerformanceAndSubstitution

namespace GermanLegalLean.BGB.PledgeEnding

open AvoidanceGrounds (Moment Observation)
open PledgeIncidentsAndCare (PledgeAt PledgeKey)
open MovablePledges (SecuredClaimActivation)

abbrev dependencySource := "bgb.1252.1.extinction-together-with-secured-claim"
abbrev returnSource := "bgb.1253.1.1.extinction-on-return-to-pledgor-or-owner"
abbrev reservationSource := "bgb.1253.1.2.reservation-of-continuance-ineffective"
abbrev possessionSource := "bgb.1253.2.1.presumption-from-possession-by-pledgor-or-owner"
abbrev receivedFromSource := "bgb.1253.2.2.presumption-from-later-possession-derived-by-third-party"
abbrev permanentPledgorSource := "bgb.1254.1.pledgors-return-claim-on-permanent-defence"
abbrev permanentOwnerSource := "bgb.1254.2.same-return-claim-of-owner"
abbrev waiverSource := "bgb.1255.1.1.creditors-relinquishment-declaration-suffices"
abbrev consentSource := "bgb.1255.2.1.consent-of-holder-of-burden-required"
abbrev beneficiarySource := "bgb.1255.2.2.consent-declared-to-beneficiary"
abbrev irrevocableSource := "bgb.1255.2.2.consent-irrevocable"
abbrev unitySource := "bgb.1256.1.1.extinction-on-coincidence-of-pledge-and-title"
abbrev claimBurdenSource := "bgb.1256.1.2.no-extinction-while-claim-encumbered"
abbrev interestSource := "bgb.1256.2.1.continuation-deemed-to-extent-of-legal-interest"

private def fact (label : String) (e : Evidence) (refs : List String) : Guard := .fact label e refs
private def gap (label : String) (refs : List String) : Guard := fact label .unknown refs
private def otherFinding (label : String) (e : Evidence) (notYetEstablished : String) (refs : List String) : Guard :=
  .all [.deny (fact label e refs), gap notYetEstablished refs]
private def tick (o : Observation) : Option Tick := o.when?.bind Moment.tick?
private def before (a b : Moment) : Bool := a.noLaterThan b && !b.noLaterThan a
private def same (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a

private def compareAt (l r : Observation) (accept : Moment → Moment → Bool)
    (label : String) (refs : List String) : Guard :=
  match l, r with
  | .occurred a, .occurred b => .check label (accept a b)
  | .disputed, _ | _, .disputed => fact label .disputed refs
  | .absent, _ | _, .absent => fact label .no refs
  | _, _ => gap label refs

private def atSameTime (l r : Observation) : Bool :=
  match l, r with
  | .occurred a, .occurred b => same a b
  | _, _ => false

private def emit (id : String) (refs : List String) (subject result : String) (guard : Guard)
    (when : Option Tick := none) : Branch String :=
  ⟨id, refs.eraseDups, subject, result, guard, if guard.established then when else none⟩

structure BeforeEnding where
  security : PledgeAt
  activation : SecuredClaimActivation
  pledgor : String
  debtor : String
  identifiedPledgorOfThisPledge : Evidence := .unknown
  identifiedCurrentDebtorOfThisClaim : Evidence := .unknown
  deriving Repr

def BeforeEnding.asOf (b : BeforeEnding) := b.security.pledge.context.asOf

def BeforeEnding.key (b : BeforeEnding) := b.security.key

def BeforeEnding.claim (b : BeforeEnding) := b.security.pledge.claim.id

private def BeforeEnding.atEvent (b : BeforeEnding) (o : Observation) (refs : List String) : Guard :=
  .all [b.security.guard refs, o.seen b.asOf "Einschlägiger Vorgang ist bis zur Prüfung eingetreten" refs,
    compareAt b.security.atTime o Moment.noLaterThan "Pfandposition ist für den vorgelagerten Prüfzeitpunkt belegt" refs]

inductive DebtEndingBasis where
  | performedToCreditor (performance : PerformanceAndSubstitution.Fulfilment)
  | assessed (reason : String) (completeExtinctionOfThisDebt : Evidence)
  | partialOnly (debtorStillOwesSecuredRemainder : Evidence)
  | assignedOnly (debtContinuesWithAnotherCreditor : Evidence)
  | unknown | disputed
  deriving Repr

structure DebtEnding where
  pledge : PledgeKey
  claim : String
  occurred : Observation
  basis : DebtEndingBasis := .unknown
  deriving Repr

def DebtEnding.complete (d : DebtEnding) (b : BeforeEnding) : Guard :=
  let refs := [dependencySource]
  if d.pledge != b.key || d.claim != b.claim then
    gap "Erlöschensnachweis für genau das Pfand und die gesicherte Forderung" refs
  else .all [b.atEvent d.occurred refs, b.security.secures b.activation refs,
    match d.basis with
    | .performedToCreditor f =>
      if f.matter.key.obligation != d.claim || f.matter.key.debtor != b.debtor || f.matter.key.creditor != b.security.holder then
        gap "Erfüllungsnachweis gehört zur gesicherten Forderung und ihren damaligen Beteiligten" refs
      else
        let result := f.directRule
        .all [result.guard,
          fact "Die geprüfte leistungsverpflichtete Person ist der Schuldner genau dieser Sicherungsforderung" b.identifiedCurrentDebtorOfThisClaim refs,
          match result.eventAt, tick d.occurred with
          | some paidAt, some t => .check "Der Erfüllungsbefund und das Forderungserlöschen verwenden denselben Zeitpunkt" (paidAt == t)
          | _, _ => gap "Für den gleichen Zeitpunkt bestätigtes Bewirken der ganzen Leistung" refs]
    | .assessed reason effect => .all [.check "Rechtsgrund des Erlöschens ist konkret bezeichnet" !reason.isEmpty,
        fact "Die identifizierte Sicherungsforderung ist in vollem Umfang erloschen" effect refs]
    | .partialOnly continues => otherFinding "Ein gesicherter Restbetrag bleibt nach der Teilleistung bestehen" continues
        "Vollständiges Erlöschen nach einem anderen belegten Tatbestand" refs
    | .assignedOnly continues => otherFinding "Dieselbe Forderung besteht nach Gläubigerwechsel fort" continues
        "Vollständiges Erlöschen nach einem anderen belegten Tatbestand" refs
    | .unknown => gap "Die konkrete Forderung ist rechtlich vollständig erloschen" refs
    | .disputed => fact "Vollständiges Erlöschen dieser Forderung ist streitig" .disputed refs]

def debtExtinctionRule (b : BeforeEnding) (d : DebtEnding) : Branch String :=
  let refs := [dependencySource] ++ (match d.basis with
    | .performedToCreditor _ => [PerformanceAndSubstitution.throughCreditor]
    | _ => [])
  emit "1252-the-pledge-extinguishes-with-the-secured-debt" refs b.key.id
    "Mit dem vollständigen Erlöschen der konkret gesicherten Forderung erlischt das bezeichnete Pfandrecht." (d.complete b) (tick d.occurred)

inductive ProtectedPerson where
  | pledgor | owner
  deriving BEq, Repr

structure RoleWitness where
  pledge : PledgeKey
  person : String
  role : ProtectedPerson
  assessedAt : Observation
  ownerOfTheExactCollateralAtThisTime : Evidence := .unknown
  deriving Repr

private def RoleWitness.holds (r : RoleWitness) (b : BeforeEnding) (person : String) (atTime : Observation)
    (refs : List String) : Guard :=
  if r.pledge != b.key || r.person != person then gap "Eigentümer oder Verpfänder für genau diese Person und Sache" refs
  else .all [.check "Rechtlich einschlägige Person ist konkret bezeichnet" !person.isEmpty,
    r.assessedAt.seen b.asOf "Feststellung der Stellung des Rückgabe- oder Erklärungsempfängers" refs,
    compareAt r.assessedAt atTime same "Rechtlich erhebliche Beteiligtenstellung ist genau zum Vorgang geprüft" refs,
    match r.role with
    | .pledgor => .all [.check "Empfänger ist der dem konkreten Pfand zugeordnete Verpfänder" (person == b.pledgor && !b.pledgor.isEmpty),
        fact "Verpfänderstellung ist für diese Sicherungsbeziehung rechtlich festgestellt" b.identifiedPledgorOfThisPledge refs]
    | .owner => fact "Empfänger ist rechtlich Eigentümer gerade der Pfandsache oder des verpfändeten Anteils"
        r.ownerOfTheExactCollateralAtThisTime refs]

structure ActualReturn where
  pledge : PledgeKey
  id : String
  returningHolder : String
  recipient : String
  occurred : Observation
  role : RoleWitness
  legallyReturnsTheSpecificPledgedPossession : Evidence := .unknown
  samePledgeeReturnsAtThisTime : Evidence := .unknown
  deriving Repr

def ActualReturn.qualifies (r : ActualReturn) (b : BeforeEnding) : Guard :=
  let refs := [returnSource]
  if r.pledge != b.key then gap "Rückgabeakte für das konkret geprüfte Pfand" refs
  else .all [b.atEvent r.occurred refs,
    .check "Rückgabevorgang und Beteiligte sind bestimmt" (!r.id.isEmpty && !r.recipient.isEmpty && r.recipient != r.returningHolder),
    .check "Rückgebender ist der belegte bisherige Pfandgläubiger" (r.returningHolder == b.security.holder),
    fact "Der bisher belegte Pfandgläubiger gibt das Pfand zu dieser Zeit selbst oder rechtlich zurechenbar zurück"
      r.samePledgeeReturnsAtThisTime refs,
    r.role.holds b r.recipient r.occurred refs,
    fact "Der rechtlich erhebliche Pfandbesitz wurde durch die konkrete Rückgabe aufgegeben und entsprechend zurückübertragen"
      r.legallyReturnsTheSpecificPledgedPossession refs]

structure ReturnReservation where
  pledge : PledgeKey
  returnAct : String
  issuer : String
  asserted : Observation
  assertedContinuanceForThatReturn : Evidence := .unknown
  deriving Repr

def returnExtinctionRules (b : BeforeEnding) (r : ActualReturn) (reservation : Option ReturnReservation := none) : List (Branch String) :=
  let ended := emit "1253-the-pledge-extinguishes-through-actual-return" [returnSource] b.key.id
    "Die nachgewiesene Rückgabe durch den Pfandgläubiger an den Verpfänder oder Eigentümer lässt das Pfandrecht erlöschen."
    (r.qualifies b) (tick r.occurred)
  match reservation with
  | none => [ended]
  | some v =>
    let refs := [reservationSource]
    let applies := if v.pledge != b.key || v.returnAct != r.id || v.issuer != r.returningHolder then
      gap "Vorbehalt von diesem Pfandgläubiger für genau diesen Rückgabevorgang" refs
    else .all [v.asserted.seen b.asOf "Vorbehalt ist tatsächlich erklärt worden" refs,
      compareAt v.asserted r.occurred Moment.noLaterThan "Vorbehalt ist spätestens mit der bezeichneten Rückgabe erklärt" refs,
      fact "Die konkrete Erklärung soll das Pfandrecht trotz dieser Rückgabe fortdauern lassen" v.assertedContinuanceForThatReturn refs]
    [ended, emit "1253-continuance-reservation-is-ineffective-on-return" refs b.key.id
      "Der für die tatsächlich erfolgte Rückgabe erklärte Fortdauervorbehalt ist unwirksam."
      (.all [ended.guard, applies]) (tick r.occurred)]

structure DerivedPossession where
  predecessor : RoleWitness
  acquisition : Observation
  legallyObtainedFromThatParty : Evidence := .unknown
  sameTickStrictlyAfterCreation : Evidence := .unknown
  deriving Repr

inductive PossessionOrigin where
  | privileged (recipient : RoleWitness)
  | thirdParty (derivation : DerivedPossession)
  | unknown | disputed
  deriving Repr

structure ReturnPresumption where
  pledge : PledgeKey
  id : String
  holder : String
  assessedAt : Observation
  possessesTheExactCollateral : Evidence := .unknown
  origin : PossessionOrigin := .unknown
  deriving Repr

structure ReturnRebuttal where
  pledge : PledgeKey
  presumption : String
  assessedAt : Observation
  decisiveContraryProofForThisReturn : Evidence := .unknown
  deriving Repr

private def ReturnPresumption.base (p : ReturnPresumption) (b : BeforeEnding) (refs : List String) : Guard :=
  if p.pledge != b.key then gap "Besitzbefund für genau diese Pfandsache" refs
  else .all [b.atEvent p.assessedAt refs,
    .check "Besitzbefund und gegenwärtiger Besitzer sind bezeichnet" (!p.id.isEmpty && !p.holder.isEmpty),
    fact "Der bezeichnete Besitzer hat den rechtlich relevanten Besitz an genau dieser Pfandsache" p.possessesTheExactCollateral refs]

private def ReturnPresumption.routes (p : ReturnPresumption) (b : BeforeEnding) : Guard × Guard :=
  let directRefs := [possessionSource]
  let thirdRefs := [receivedFromSource]
  match p.origin with
  | .privileged r => (.all [p.base b directRefs, r.holds b p.holder p.assessedAt directRefs], .bottom)
  | .thirdParty d =>
    let subsequent : Guard := match b.security.pledge.completed, d.acquisition with
      | .occurred first, .occurred later =>
        if same first later then fact "Besitzerwerb des Dritten ist am gleichen Zeitpunkt nach der Pfandentstehung eingeordnet"
          d.sameTickStrictlyAfterCreation thirdRefs
        else .check "Dritter erwirbt den Besitz erst nach der Entstehung des Pfandrechts" (before first later)
      | _, _ => compareAt b.security.pledge.completed d.acquisition before "Dritter erwirbt Besitz nach der Entstehung des Pfandrechts" thirdRefs
    (.bottom, .all [p.base b thirdRefs,
      .check "Drittem Besitzer ist ein von ihm verschiedener Besitzvorgänger zugeordnet"
        (!d.predecessor.person.isEmpty && p.holder != d.predecessor.person && p.holder != b.security.holder),
      d.predecessor.holds b d.predecessor.person d.acquisition thirdRefs,
      d.acquisition.seen b.asOf "Tatsächlicher Erwerb des Besitzes durch den Dritten" thirdRefs,
      compareAt d.acquisition p.assessedAt Moment.noLaterThan "Erwerb liegt bei Prüfung des fortbestehenden Drittbesitzes vor" thirdRefs,
      subsequent,
      fact "Der Dritte erlangte gerade den noch geprüften Besitz vom Verpfänder oder Eigentümer"
        d.legallyObtainedFromThatParty thirdRefs])
  | .unknown => (.all [p.base b directRefs, gap "Stellung des Besitzers als Verpfänder oder Eigentümer" directRefs],
      .all [p.base b thirdRefs, gap "Erwerbsweg eines möglichen Drittbesitzers" thirdRefs])
  | .disputed => (.all [p.base b directRefs, fact "Stellung des gegenwärtigen Besitzers ist streitig" .disputed directRefs],
      .all [p.base b thirdRefs, fact "Möglicher Drittbesitz ist streitig" .disputed thirdRefs])

def returnPresumptionRules (b : BeforeEnding) (p : ReturnPresumption)
    (rebuttal : Option ReturnRebuttal := none) : List (Branch String) :=
  let (direct, derived) := p.routes b
  let refs := [possessionSource, receivedFromSource]
  let contrary := match rebuttal with
    | none => gap "Ob die Vermutung im konkreten Verfahren widerlegt ist" refs
    | some x =>
      if x.pledge != b.key || x.presumption != p.id || !atSameTime x.assessedAt p.assessedAt then
        gap "Gegenbeweis zur gleichen Besitzvermutung am maßgeblichen Prüfzeitpunkt" refs
      else fact "Rechtlich durchgreifender Gegenbeweis gegen die Rückgabe ist für diesen Befund festgestellt"
        x.decisiveContraryProofForThisReturn refs
  [emit "1253-direct-possession-triggers-the-return-presumption" [possessionSource] b.key.id
      "Der belegte Besitz beim Verpfänder oder Eigentümer löst die gesetzliche Rückgabevermutung aus." direct (tick p.assessedAt),
   emit "1253-later-derived-possession-triggers-the-return-presumption" [receivedFromSource] b.key.id
      "Der Besitz des Dritten löst die Vermutung aus, weil er ihn nach der Pfandentstehung vom Verpfänder oder Eigentümer erlangte." derived (tick p.assessedAt),
   emit "1253-unrebutted-presumption-carries-extinction-for-this-review" (returnSource :: refs) b.key.id
      "Aufgrund der in dieser Prüfung unwiderlegten Rückgabevermutung wird das Pfandrecht als erloschen behandelt. Der genaue Rückgabezeitpunkt bleibt offen."
      (.all [.any [direct, derived], .deny contrary])]

inductive DefenceEffect where
  | permanentlyAgainstThePledge (independentLegalQualification : Evidence)
  | temporarilyAgainstThePledge (independentLegalQualification : Evidence)
  | againstPersonalDebtOnly (independentLegalQualification : Evidence)
  | unknown | disputed
  deriving Repr

structure PermanentDefence where
  pledge : PledgeKey
  claim : String
  id : String
  assessedAt : Observation
  effect : DefenceEffect := .unknown
  deriving Repr

def PermanentDefence.blocksEnforcement (d : PermanentDefence) (b : BeforeEnding) : Guard :=
  let refs := [permanentPledgorSource, permanentOwnerSource]
  if d.pledge != b.key || d.claim != b.claim || !atSameTime d.assessedAt b.security.atTime then
    gap "Einrede für dieses Pfandrecht und genau denselben Beurteilungszeitpunkt" refs
  else .all [b.atEvent d.assessedAt refs, .check "Die konkrete Einrede ist bezeichnet" !d.id.isEmpty,
    match d.effect with
    | .permanentlyAgainstThePledge applies => fact "Die konkret zugeordnete Einrede schließt die Geltendmachung dieses Pfandrechts dauerhaft aus" applies refs
    | .temporarilyAgainstThePledge applies => otherFinding "Die Einrede hemmt nur vorübergehend" applies
        "Eigenständige dauerhaft durchgreifende Einrede gegen das Pfandrecht" refs
    | .againstPersonalDebtOnly applies => otherFinding "Die Einrede betrifft nur den persönlichen Anspruch" applies
        "Eigenständige dauerhaft durchgreifende Einrede gegen das Pfandrecht" refs
    | .unknown => gap "Dauernde Wirkung gegen das konkrete Pfandrecht" refs
    | .disputed => fact "Dauernde Wirkung der Einrede gegen dieses Pfandrecht ist streitig" .disputed refs]

def permanentDefenceReturnRule (b : BeforeEnding) (d : PermanentDefence) (claimant : RoleWitness) : Branch String :=
  let src := match claimant.role with | .pledgor => permanentPledgorSource | .owner => permanentOwnerSource
  emit "1254-protected-person-can-demand-return-on-permanent-defence" [src] b.key.id
    s!"{claimant.person} kann aufgrund der dauerhaft durchgreifenden Einrede die Rückgabe des bezeichneten Pfandes verlangen."
    (.all [d.blocksEnforcement b, claimant.holds b claimant.person d.assessedAt [src]]) (tick d.assessedAt)

structure Waiver where
  pledge : PledgeKey
  id : String
  declarant : String
  toParty : RoleWitness
  received : Observation
  legallyEffectiveDeclarationApartFromRequiredConsent : Evidence := .unknown
  samePledgeeAtDeclaration : Evidence := .unknown
  deriving Repr

def Waiver.declared (w : Waiver) (b : BeforeEnding) : Guard :=
  let refs := [waiverSource]
  if w.pledge != b.key then gap "Aufgabeerklärung für das bezeichnete Pfandrecht" refs
  else .all [b.atEvent w.received refs,
    .check "Erklärender ist der belegte Pfandgläubiger und die Erklärung ist bestimmt" (w.declarant == b.security.holder && !w.id.isEmpty),
    fact "Der erklärte Verzicht ist diesem zu diesem Zeitpunkt maßgeblichen Pfandgläubiger rechtlich zurechenbar" w.samePledgeeAtDeclaration refs,
    w.toParty.holds b w.toParty.person w.received refs,
    fact "Die empfangsbedürftige Erklärung gibt dieses Pfandrecht auf und ist abgesehen von einer Drittzustimmung rechtlich wirksam"
      w.legallyEffectiveDeclarationApartFromRequiredConsent refs]

structure RightOnPledge where
  id : String
  holder : String
  encumbersThisPledgeAtReviewedDeclaration : Evidence := .unknown
  deriving Repr

structure ThirdConsent where
  waiver : String
  pledge : PledgeKey
  right : String
  grantor : String
  addressee : String
  received : Observation
  legallyBeneficiaryOfThisConsent : Evidence := .unknown
  approvalEffectiveApartFromRecipientAndTiming : Evidence := .unknown
  deriving Repr

structure WaiverLedger where
  pledge : PledgeKey
  waiver : String
  atDeclaration : Observation
  rights : List RightOnPledge
  completeRights : Evidence := .unknown
  consents : List ThirdConsent := []
  completeConsentInquiry : Evidence := .unknown
  deriving Repr

inductive WaiverTiming where
  | atDeclaration
  | individuallyAssessed (effectAt : Observation) (legalTimingOfThisWaiverAndAllRequiredConsents : Evidence)
  deriving Repr

private def WaiverLedger.bound (l : WaiverLedger) (w : Waiver) (b : BeforeEnding) :=
  l.pledge == b.key && l.waiver == w.id && atSameTime l.atDeclaration w.received

private def WaiverLedger.incompatibleRights (l : WaiverLedger) : Bool :=
  l.rights.any fun first => !first.id.isEmpty && l.rights.any fun second =>
    first.id == second.id &&
    ((first.holder != second.holder && first.encumbersThisPledgeAtReviewedDeclaration == .yes &&
      second.encumbersThisPledgeAtReviewedDeclaration == .yes) ||
      (first.encumbersThisPledgeAtReviewedDeclaration == .yes && second.encumbersThisPledgeAtReviewedDeclaration == .no))

private def RightOnPledge.required (r : RightOnPledge) (w : Waiver) : Guard :=
  let refs := [consentSource]
  if r.id.isEmpty || r.holder.isEmpty then gap "Identität des belastenden Drittrechts und seines Inhabers" refs
  else .all [.check "Rechtsinhaber ist ein Dritter gegenüber dem Pfandgläubiger" (r.holder != w.declarant),
    fact "Dieses Recht des Dritten belastet das aufzugebende Pfandrecht im geprüften Zeitpunkt" r.encumbersThisPledgeAtReviewedDeclaration refs]

private def ThirdConsent.binds (c : ThirdConsent) (w : Waiver) (b : BeforeEnding) (right : RightOnPledge) : Bool :=
  c.pledge == b.key && c.waiver == w.id && c.right == right.id && c.grantor == right.holder

private def ThirdConsent.beneficiaryGuard (c : ThirdConsent) (b : BeforeEnding) : Guard :=
  let refs := [beneficiarySource]
  .all [.check "Empfänger der Zustimmung ist konkret bezeichnet" !c.addressee.isEmpty,
    c.received.seen b.asOf "Zustimmung ist dem Adressaten erteilt worden" refs,
    fact "Der bezogen auf diese Zustimmung Begünstigte ist gerade der Adressat" c.legallyBeneficiaryOfThisConsent refs]

private def ThirdConsent.valid (c : ThirdConsent) (b : BeforeEnding) : Guard :=
  .all [c.beneficiaryGuard b, fact "Die Erklärung gibt die rechtlich einschlägige Zustimmung des Inhabers zu dieser Aufgabe wieder"
    c.approvalEffectiveApartFromRecipientAndTiming [consentSource]]

private def ThirdConsent.timely (c : ThirdConsent) (w : Waiver) (timing : WaiverTiming) : Guard :=
  let refs := [consentSource]
  match timing with
  | .atDeclaration => compareAt c.received w.received Moment.noLaterThan "Zustimmung liegt bei der Erklärung bereits vor" refs
  | .individuallyAssessed _ effect => fact "Gesamte zeitliche Wirksamkeit einschließlich etwaiger späterer Zustimmungen ist rechtlich geprüft" effect refs

private def WaiverLedger.required (l : WaiverLedger) (w : Waiver) : Guard :=
  let refs := [consentSource]
  .any ((l.rights.map (·.required w)) ++ [.all [.deny (fact "Liste der belastenden Rechte ist vollständig" l.completeRights refs),
    gap "Gegebenenfalls weiteres Drittrecht" refs]])

private def WaiverLedger.cleared (l : WaiverLedger) (w : Waiver) (b : BeforeEnding) (timing : WaiverTiming) : Guard :=
  let refs := [consentSource]
  let completeness := if l.completeRights == .no then .unknown else l.completeRights
  .all [fact "Belastende Drittrechte sind zu dieser Aufgabe umfassend ermittelt" completeness refs,
    .all (l.rights.map fun r =>
      let corresponding := l.consents.filter (·.binds w b r)
      let approved := .any ((corresponding.map fun c => .all [c.valid b, c.timely w timing]) ++
        [.all [.deny (fact "Ermittlung der Zustimmungen der konkret beteiligten Inhaber ist vollständig" l.completeConsentInquiry refs),
          gap "Gegebenenfalls weitere wirksame Zustimmung zu genau dieser Aufgabe" refs]])
      .any [.deny (r.required w), approved])]

private def WaiverTiming.effect (t : WaiverTiming) (w : Waiver) (b : BeforeEnding) : Observation × Guard :=
  match t with
  | .atDeclaration => (w.received, .top)
  | .individuallyAssessed atTime verified => (atTime, .all [
      atTime.seen b.asOf "Rechtlich festgestellter maßgeblicher Eintritt der Aufhebung" [waiverSource],
      compareAt w.received atTime Moment.noLaterThan "Aufhebung wird frühestens mit Wirksamkeit der Aufgabeerklärung angesetzt" [waiverSource],
      fact "Dieser Wirksamkeitszeitpunkt berücksichtigt die konkrete Zustimmungslage und die dafür maßgeblichen zeitlichen Regeln" verified [waiverSource, consentSource]])

def waiverRules (b : BeforeEnding) (w : Waiver) (l : WaiverLedger) (timing : WaiverTiming := .atDeclaration) : List (Branch String) :=
  let waived := w.declared b
  let (reference, effective) := timing.effect w b
  let refs := [waiverSource, consentSource]
  let (needed, cleared) := if !l.bound w b then
      (gap "Belastungsliste für genau diese Aufgabeerklärung" refs, gap "Zustimmungen zur selben Aufgabe" refs)
    else if l.incompatibleRights then
      let disputed := fact "Identität oder Belastungswirkung desselben Drittrechts ist widersprüchlich belegt" .disputed refs
      (disputed, disputed)
    else (l.required w, l.cleared w b timing)
  let details := if l.bound w b && !l.incompatibleRights then l.consents.flatMap fun c =>
    match l.rights.find? (c.binds w b) with
    | none => []
    | some right =>
      let applies := right.required w
      [emit "1255-consent-is-declared-to-that-beneficiary" [beneficiarySource] c.right
          "Die konkret zugeordnete Zustimmung ist der Person erklärt, zu deren Gunsten sie erfolgt." (.all [applies, c.beneficiaryGuard b]) (tick c.received),
       emit "1255-effectively-given-consent-is-irrevocable" [irrevocableSource] c.right
          "Die wirksam erteilte Zustimmung des betroffenen Dritten ist unwiderruflich." (.all [applies, c.valid b]) (tick c.received)]
    else []
  [emit "1255-relinquishment-declared-to-owner-or-pledgor" [waiverSource] b.key.id
      "Der Pfandgläubiger hat dem Verpfänder oder Eigentümer die Aufgabe dieses Pfandrechts erklärt." waived (tick w.received),
   emit "1255-third-party-consent-is-required-for-burdened-pledge" [consentSource] b.key.id
      "Der Inhaber des festgestellten Drittrechts muss der konkreten Aufhebung zustimmen." needed (tick w.received),
   emit "1255-relinquishment-effects-extinction" refs b.key.id
      "Die Erklärung des Pfandgläubigers hebt das Pfandrecht rechtsgeschäftlich auf, weil etwaig erforderliche Zustimmungen vorliegen."
      (.all [waived, cleared, effective]) (tick reference)] ++ details

structure Merger where
  pledge : PledgeKey
  claim : String
  owner : String
  holder : String
  scope : String
  coincidedSince : Observation
  reviewedAt : Observation
  titleForThatScopeAtCoincidence : Evidence := .unknown
  holderOfThatPledgeBeforeApplyingExtinction : Evidence := .unknown
  stillCombinedSinceTheIdentifiedEvent : Evidence := .unknown
  deriving Repr

structure ClaimBurden where
  pledge : PledgeKey
  claim : String
  scope : String
  reviewedAt : Observation
  claimSubjectToThirdPersonsRight : Evidence := .unknown
  deriving Repr

structure LegalInterest where
  pledge : PledgeKey
  owner : String
  scope : String
  reviewedAt : Observation
  basis : String
  legallyQualifyingInterestInContinuation : Evidence := .unknown
  deriving Repr

def Merger.coincides (m : Merger) (b : BeforeEnding) : Guard :=
  let refs := [unitySource]
  if m.pledge != b.key || m.claim != b.claim then gap "Zusammentreffen betrifft dasselbe Pfand und dieselbe Forderung" refs
  else .all [b.atEvent m.coincidedSince refs,
    match m.reviewedAt with
    | .occurred _ => .all [m.reviewedAt.seen b.asOf "Zeitpunkt, auf den sich die Zustandsprüfung bezieht" refs,
        compareAt m.coincidedSince m.reviewedAt Moment.noLaterThan "Zusammentreffen ist am Beurteilungszeitpunkt bereits eingetreten" refs]
    | _ => .top,
    .check "Eigentum und Pfandrecht haben dieselbe bezeichnete Person und der Umfang ist bestimmt" (!m.owner.isEmpty && m.owner == m.holder && !m.scope.isEmpty),
    fact "Beim Zusammentreffen ist diese Person im bezeichneten Umfang Eigentümer" m.titleForThatScopeAtCoincidence refs,
    fact "Dieser Person ist das Pfandrecht für die identifizierte Sicherungsforderung beim Zusammentreffen vor Anwendung des Erlöschenstatbestands zuzurechnen"
      m.holderOfThatPledgeBeforeApplyingExtinction refs]

private def ClaimBurden.blocks (j : ClaimBurden) (m : Merger) (reference : Observation) : Guard :=
  let refs := [claimBurdenSource]
  if j.pledge != m.pledge || j.claim != m.claim || j.scope != m.scope || !atSameTime j.reviewedAt reference then
    gap "Befund zur Belastung genau der gesicherten Forderung im geprüften Umfang am maßgeblichen Ereigniszeitpunkt" refs
  else fact "Gesicherte Forderung ist am maßgeblichen Ereigniszeitpunkt im geprüften Umfang mit dem Recht eines Dritten belastet"
    j.claimSubjectToThirdPersonsRight refs

private def LegalInterest.protects (i : LegalInterest) (m : Merger) (reference : Observation) : Guard :=
  let refs := [interestSource]
  if i.pledge != m.pledge || i.owner != m.owner || i.scope != m.scope || !atSameTime i.reviewedAt reference then
    gap "Befund zum rechtlichen Interesse genau dieses Eigentümers hinsichtlich des betroffenen Pfandrechtsumfangs am maßgeblichen Ereigniszeitpunkt" refs
  else if i.basis.isEmpty then gap "Sachliche und rechtliche Grundlage des Fortbestandsinteresses" refs
  else fact s!"Rechtliches Interesse des Eigentümers in genau diesem Umfang und am maßgeblichen Ereigniszeitpunkt ist geprüft ({i.basis})"
    i.legallyQualifyingInterestInContinuation refs

/-- Positive Prüfung der Schutzkontinuität ab dem konkreten historischen Zusammenfallen.
    `endAt` bezeichnet den späteren Bewertungszeitpunkt oder die Grenze unmittelbar vor dem erstmaligen Wegfall. -/
structure MergerProtectionSpan where
  pledge : PledgeKey
  claim : String
  owner : String
  scope : String
  beginning : Observation
  endAt : Observation
  atLeastOneApplicableProtectionThroughout : Evidence := .unknown
  deriving Repr

def MergerProtectionSpan.coverage (s : MergerProtectionSpan) (m : Merger) (b : BeforeEnding) : Guard :=
  let refs := [claimBurdenSource, interestSource]
  if s.pledge != m.pledge || s.claim != m.claim || s.owner != m.owner || s.scope != m.scope ||
      !atSameTime s.beginning m.coincidedSince then
    gap "Verlaufsbeleg beginnt beim selben Zusammenfallen und betrifft denselben Sicherungsumfang" refs
  else .all [s.endAt.seen b.asOf "Belegtes Ende des konkret geprüften Verlaufs" refs,
    m.reviewedAt.seen b.asOf "Späterer Beurteilungszeitpunkt" refs,
    compareAt s.beginning s.endAt before "Verlauf betrifft einen Zeitraum nach dem Zusammenfallen" refs,
    compareAt s.endAt m.reviewedAt Moment.noLaterThan "Maßgeblicher Verlauf liegt im Prüfbereich" refs,
    fact "Die Positionen sind im geprüften Umfang im bezeichneten Verlauf ohne Rechtswechsel derselben Person zugeordnet"
      m.stillCombinedSinceTheIdentifiedEvent refs,
    fact "Im konkret geprüften Zeitraum greift durchgehend mindestens einer der Schutzgründe" s.atLeastOneApplicableProtectionThroughout refs]

inductive LaterMergerReview where
  | continuousProtection (coverage : MergerProtectionSpan)
  | lossOfProtection (coverageBeforeLoss : MergerProtectionSpan) (burdenAtLoss : ClaimBurden) (interestAtLoss : LegalInterest)
  deriving Repr

def mergerRules (b : BeforeEnding) (m : Merger) (thirdRight : ClaimBurden) (interest : LegalInterest)
    (later : Option LaterMergerReview := none) : List (Branch String) :=
  let merged := m.coincides b
  let obstacle := thirdRight.blocks m m.coincidedSince
  let preserved := interest.protects m m.coincidedSince
  let subject := b.key.id ++ " · " ++ m.scope
  let refs := [unitySource, claimBurdenSource, interestSource]
  let atFirstMerger := tick m.coincidedSince
  [emit "1256-coincidence-extinguishes-the-pledge-in-this-scope" refs subject
      "Beim festgestellten Zusammentreffen erlischt das Pfandrecht im geprüften Umfang, weil zu diesem Zeitpunkt keiner der Schutzgründe greift."
      (.all [merged, .deny obstacle, .deny preserved]) atFirstMerger,
   emit "1256-existing-burden-on-the-claim-prevents-extinction" [claimBurdenSource] subject
      "Das Pfandrecht erlischt beim Zusammentreffen im geprüften Umfang wegen des Rechts eines Dritten an der gesicherten Forderung noch nicht."
      (.all [merged, obstacle]) atFirstMerger,
   emit "1256-pledge-deemed-to-continue-to-extent-of-legal-interest" [interestSource] subject
      "Das Pfandrecht gilt beim Zusammentreffen in dem Umfang als nicht erloschen, in dem das dort festgestellte rechtliche Interesse des Eigentümers reicht."
      (.all [merged, preserved]) atFirstMerger] ++
  let initiallyProtected : Guard := .all [merged, .any [obstacle, preserved]]
  match later with
  | none => []
  | some (.continuousProtection span) =>
    let throughReview := if atSameTime span.endAt m.reviewedAt then .top else
      gap "Schutzverlauf erfasst den ganzen Zeitraum bis zum späteren Beurteilungszeitpunkt" refs
    [emit "1256-protection-continuously-prevents-extinction-by-coincidence-through-review" refs subject
      "Seit dem Zusammentreffen verhindert der belegte durchgängige Schutz das Erlöschen nach § 1256 bis zum späteren Beurteilungszeitpunkt."
      (.all [initiallyProtected, span.coverage m b, throughReview]) (tick span.endAt)]
  | some (.lossOfProtection span burdenAtLoss interestAtLoss) =>
    [emit "1256-loss-of-the-last-protection-extinguishes-the-pledge" refs subject
      "Als der letzte Schutzgrund nach einem durchgehend geschützten Verlauf entfällt, erlischt das Pfandrecht im geprüften Umfang."
      (.all [initiallyProtected, span.coverage m b, .deny (burdenAtLoss.blocks m span.endAt),
        .deny (interestAtLoss.protects m span.endAt)]) (tick span.endAt)]

namespace Examples

def date (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip 2031 month day, 0⟩
def atDate (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Observation := .occurred (date month day)
def creditor := "Tara"
def debtor := "Mika"
def pledgor := "Ilay"
def claim := "Gesicherte Forderung P45"
def collateral : MovablesTitle.Object := ⟨⟨"Bewegliche Maschine M45", .movable⟩, none⟩

def createPledge (id : String) (object : MovablesTitle.Object) : MovablePledges.PledgeCase := {
  context := ⟨id, object, pledgor, creditor, date 8 25, .yes,
    [⟨object.key, date 1 2, .before, .ownership pledgor, .yes⟩,
     ⟨object.key, date 1 2, .before, .directPossession pledgor, .yes⟩,
     ⟨object.key, date 1 2, .atTime, .directPossession creditor, .yes⟩]⟩
  claim := ⟨claim, debtor, creditor, .yes, .present .yes⟩
  agreement := ⟨⟨object.key, pledgor, creditor, atDate 1 1, .yes⟩, claim, .yes, .yes⟩
  route := .delivery ⟨⟨object.key, pledgor, creditor, atDate 1 2, .yes⟩, .pledgor, .yes, .yes⟩ }

def assessPledge (name : String) (object : MovablesTitle.Object) (atTime : Observation) : PledgeAt :=
  ⟨createPledge name object, .byOwner, atTime, creditor, .yes⟩

def activationFor (p : PledgeAt) : SecuredClaimActivation := {
  pledge := p.key.id
  claim := p.pledge.claim.id
  exactClaimStillSecuredInThisReview := .yes }

def prior : BeforeEnding :=
  let position := assessPledge "Pfand P45" collateral (atDate 2 1)
  ⟨position, activationFor position, pledgor, debtor, .yes, .yes⟩

def paymentAt := atDate 2 8

def fullPerformance : PerformanceAndSubstitution.Fulfilment :=
  let obligation : CreditorDefault.Performance := ⟨claim, "Vollständige Geldleistung G", "Gesicherter Betrag", debtor, creditor⟩
  let point := (tick paymentAt).getD 0
  let horizon := (date 8 25).tick?.getD 0
  let matter : PerformancePlaceAndTime.Case := ⟨obligation, ⟨"Forderung entsteht", 100, .yes⟩, horizon, .yes, .yes⟩
  let delivery : PerformanceAndSubstitution.Delivery :=
    ⟨"Zahlungsakt Z45", obligation, "Offener Schuldumfang vollständig ausgeglichen", debtor, creditor,
      ⟨"Vollzahlung an Tara", point, .yes⟩, .yes, .yes, .yes⟩
  ⟨matter, delivery, .debtor, .yes⟩

def fullyPaid : DebtEnding := ⟨prior.key, claim, paymentAt, .performedToCreditor fullPerformance⟩

def otherFullPayment : PerformanceAndSubstitution.Fulfilment :=
  let key := {fullPerformance.matter.key with obligation := "Andere Schuld F46"}
  { fullPerformance with matter := {fullPerformance.matter with key}, performance := {fullPerformance.performance with key} }

def asPledgor (when : Observation) : RoleWitness := ⟨prior.key, pledgor, .pledgor, when, .unknown⟩
def asOwner (name : String) (when : Observation) : RoleWitness := ⟨prior.key, name, .owner, when, .yes⟩
def returnedAt := atDate 3 12

def actualReturn : ActualReturn :=
  ⟨prior.key, "Rückgabe R45", creditor, pledgor, returnedAt, asPledgor returnedAt, .yes, .yes⟩

def reserve : ReturnReservation := ⟨prior.key, actualReturn.id, creditor, returnedAt, .yes⟩

def checkPossession := atDate 4 25

def possession : ReturnPresumption :=
  ⟨prior.key, "Besitzprüfung BP45", pledgor, checkPossession, .yes, .privileged (asPledgor checkPossession)⟩

def acquisition := atDate 4 3

def tracedThird : DerivedPossession := ⟨asPledgor acquisition, acquisition, .yes, .unknown⟩
def thirdPossession : ReturnPresumption := { possession with holder := "Ren", origin := .thirdParty tracedThird }

def noRebuttal : ReturnRebuttal := ⟨prior.key, possession.id, checkPossession, .no⟩

def permanent : PermanentDefence :=
  ⟨prior.key, claim, "Dauerndes dingliches Geltendmachungsverbot V45", prior.security.atTime, .permanentlyAgainstThePledge .yes⟩

def receivedWaiverAt := atDate 5 17

def waiver : Waiver := ⟨prior.key, "Aufgabe A45", creditor, asOwner "Yun" receivedWaiverAt, receivedWaiverAt, .yes, .yes⟩

def anUnburdenedPledge : WaiverLedger := ⟨prior.key, waiver.id, receivedWaiverAt, [], .yes, [], .yes⟩

def limitedRight : RightOnPledge := ⟨"Unterpfand D45", "Alma", .yes⟩
def thirdConsent : ThirdConsent := ⟨waiver.id, prior.key, limitedRight.id, limitedRight.holder,
  "Yun", atDate 5 15, .yes, .yes⟩

def burdened : WaiverLedger := { anUnburdenedPledge with rights := [limitedRight], consents := [thirdConsent] }

def matchedWaiverTime := atDate 6 10

def merger : Merger := ⟨prior.key, claim, creditor, creditor, "belegter Sicherungsumfang", matchedWaiverTime,
  matchedWaiverTime, .yes, .yes, .yes⟩

def claimNoThirdRight : ClaimBurden := ⟨prior.key, claim, merger.scope, merger.reviewedAt, .no⟩

def noInterest : LegalInterest := ⟨prior.key, creditor, merger.scope, merger.reviewedAt,
  "Kein die Rechtslage verbessernder Wegfall des nachgeordneten Pfandrechts festgestellt", .no⟩

def interest : LegalInterest := { noInterest with basis := "Belegte Sicherung des Vorrangs vor nachgeordnetem Pfandrecht", legallyQualifyingInterestInContinuation := .yes }

def mergerAtLaterReview : Merger := { merger with reviewedAt := atDate 7 11 }

def continuousMergerProtection : MergerProtectionSpan :=
  ⟨prior.key, claim, creditor, merger.scope, merger.coincidedSince, mergerAtLaterReview.reviewedAt, .yes⟩

private def support (bs : List (Branch String)) (id : String) := ((bs.find? (·.id == id)).map (·.supported)).getD false
private def refute (bs : List (Branch String)) (id : String) := ((bs.find? (·.id == id)).map (·.guard.established false)).getD false
private def openFinding (bs : List (Branch String)) (id : String) :=
  ((bs.find? (·.id == id)).map fun b => !b.supported && !(b.guard.established false)).getD false
private def branchOpen (b : Branch String) := !b.supported && !(b.guard.established false)

private def endByReturn := "1253-the-pledge-extinguishes-through-actual-return"
private def reservationFails := "1253-continuance-reservation-is-ineffective-on-return"
private def directPresumption := "1253-direct-possession-triggers-the-return-presumption"
private def derivedPresumption := "1253-later-derived-possession-triggers-the-return-presumption"
private def throughPresumption := "1253-unrebutted-presumption-carries-extinction-for-this-review"
private def extByWaiver := "1255-relinquishment-effects-extinction"
private def requireConsent := "1255-third-party-consent-is-required-for-burdened-pledge"
private def addressConsent := "1255-consent-is-declared-to-that-beneficiary"
private def irrevocably := "1255-effectively-given-consent-is-irrevocable"
private def extByCombination := "1256-coincidence-extinguishes-the-pledge-in-this-scope"
private def preservesByBurden := "1256-existing-burden-on-the-claim-prevents-extinction"
private def preservesByInterest := "1256-pledge-deemed-to-continue-to-extent-of-legal-interest"
private def continuousProtection := "1256-protection-continuously-prevents-extinction-by-coincidence-through-review"
private def lostProtection := "1256-loss-of-the-last-protection-extinguishes-the-pledge"

set_option maxRecDepth 13000
set_option maxHeartbeats 2000000

theorem claimExtinctionRequiresCompleteDischargeOfTheRightDebt :
    (debtExtinctionRule prior fullyPaid).supported = true ∧
    (debtExtinctionRule prior fullyPaid).eventAt = tick paymentAt ∧
    (debtExtinctionRule prior {fullyPaid with basis := .partialOnly .yes}).guard.established false = true ∧
    (debtExtinctionRule prior {fullyPaid with basis := .assignedOnly .yes}).guard.established false = true ∧
    branchOpen (debtExtinctionRule prior {fullyPaid with basis := .partialOnly .no}) = true ∧
    branchOpen (debtExtinctionRule prior {fullyPaid with basis := .performedToCreditor otherFullPayment}) = true ∧
    (debtExtinctionRule prior {fullyPaid with occurred := atDate 2 9}).guard.established false = true := by decide

theorem actualReturnToPledgorOrOwnerExtinguishesDespiteReservation :
    support (returnExtinctionRules prior actualReturn (some reserve)) endByReturn = true ∧
    support (returnExtinctionRules prior actualReturn (some reserve)) reservationFails = true ∧
    support (returnExtinctionRules prior {actualReturn with recipient := "Yun", role := asOwner "Yun" returnedAt}) endByReturn = true ∧
    refute (returnExtinctionRules prior {actualReturn with recipient := "Ren", role := {asOwner "Ren" returnedAt with ownerOfTheExactCollateralAtThisTime := .no}}) endByReturn = true ∧
    openFinding (returnExtinctionRules prior {actualReturn with recipient := "Ren"}) endByReturn = true := by decide

theorem possessionPresumptionRespectsSourceChronologyAndRebuttal :
    support (returnPresumptionRules prior possession (some noRebuttal)) directPresumption = true ∧
    support (returnPresumptionRules prior possession (some noRebuttal)) throughPresumption = true ∧
    support (returnPresumptionRules prior thirdPossession) derivedPresumption = true ∧
    openFinding (returnPresumptionRules prior thirdPossession) throughPresumption = true ∧
    refute (returnPresumptionRules prior {thirdPossession with origin := .thirdParty {tracedThird with
      predecessor := asPledgor (atDate 1 1), acquisition := atDate 1 1}}) derivedPresumption = true ∧
    openFinding (returnPresumptionRules prior {thirdPossession with origin := .thirdParty {tracedThird with
      predecessor := asPledgor (atDate 1 2), acquisition := atDate 1 2}}) derivedPresumption = true ∧
    refute (returnPresumptionRules prior thirdPossession (some {noRebuttal with decisiveContraryProofForThisReturn := .yes})) throughPresumption = true := by decide

theorem permanentDefenceDistinguishesPropertyFromPersonalDebt :
    (permanentDefenceReturnRule prior permanent (asPledgor permanent.assessedAt)).supported = true ∧
    (permanentDefenceReturnRule prior permanent (asOwner "Yun" permanent.assessedAt)).supported = true ∧
    (permanentDefenceReturnRule prior {permanent with effect := .againstPersonalDebtOnly .yes}
      (asPledgor permanent.assessedAt)).guard.established false = true ∧
    branchOpen (permanentDefenceReturnRule prior {permanent with effect := .temporarilyAgainstThePledge .no}
      (asOwner "Yun" permanent.assessedAt)) = true := by decide

theorem thePledgeeCanRelinquishWithEveryNecessaryProperlyAddressedConsent :
    support (waiverRules prior waiver anUnburdenedPledge) extByWaiver = true ∧
    support (waiverRules prior waiver burdened) requireConsent = true ∧
    support (waiverRules prior waiver burdened) addressConsent = true ∧
    support (waiverRules prior waiver burdened) irrevocably = true ∧
    support (waiverRules prior waiver burdened) extByWaiver = true ∧
    refute (waiverRules prior waiver { burdened with consents := [{thirdConsent with legallyBeneficiaryOfThisConsent := .no}] }) extByWaiver = true ∧
    refute (waiverRules prior waiver { burdened with rights := [limitedRight, ⟨"Nachpfand C", "Ada", .yes⟩] }) extByWaiver = true ∧
    openFinding (waiverRules prior waiver { anUnburdenedPledge with completeRights := .no }) extByWaiver = true := by decide

def foreignApprovalRecord := {burdened with
  consents := [{thirdConsent with waiver := "Fremde Aufgabe"}]
  completeConsentInquiry := .unknown }

theorem missingOrLaterOrContradictoryConsentDoesNotSupportOrdinaryEffectiveDate :
    openFinding (waiverRules prior waiver foreignApprovalRecord) extByWaiver = true ∧
    refute (waiverRules prior waiver {burdened with consents := [{thirdConsent with received := atDate 5 20}]}) extByWaiver = true ∧
    support (waiverRules prior waiver {burdened with consents := [{thirdConsent with received := atDate 5 20}]}
      (.individuallyAssessed receivedWaiverAt .yes)) extByWaiver = true ∧
    openFinding (waiverRules prior waiver {burdened with rights := [limitedRight,
      {limitedRight with encumbersThisPledgeAtReviewedDeclaration := .no}]}) extByWaiver = true := by decide

theorem mergerNeedsCoincidingPositionsAndEvaluatesBothExceptionsWithinTheirScope :
    support (mergerRules prior merger claimNoThirdRight noInterest) extByCombination = true ∧
    refute (mergerRules prior {merger with owner := "Yun"} claimNoThirdRight noInterest) extByCombination = true ∧
    support (mergerRules prior merger {claimNoThirdRight with claimSubjectToThirdPersonsRight := .yes} noInterest) preservesByBurden = true ∧
    refute (mergerRules prior merger {claimNoThirdRight with claimSubjectToThirdPersonsRight := .yes} noInterest) extByCombination = true ∧
    support (mergerRules prior merger claimNoThirdRight interest) preservesByInterest = true ∧
    refute (mergerRules prior merger claimNoThirdRight interest) extByCombination = true ∧
    openFinding (mergerRules prior merger claimNoThirdRight {interest with scope := "anderer geprüfter Teil"}) extByCombination = true := by decide

theorem mergerProtectionAtALaterTimeCannotRestoreAnExtinguishedPledge :
    let m := mergerAtLaterReview
    let relevant := (mergerRules prior m claimNoThirdRight noInterest (some (.continuousProtection continuousMergerProtection)))
    let lateInterest := {interest with reviewedAt := m.reviewedAt}
    let lateBurden := {claimNoThirdRight with reviewedAt := m.reviewedAt, claimSubjectToThirdPersonsRight := .yes}
    let unanchored := mergerRules prior m lateBurden lateInterest (some (.continuousProtection continuousMergerProtection))
    support relevant extByCombination = true ∧
    (relevant.find? (·.id == extByCombination)).bind Branch.eventAt = tick m.coincidedSince ∧
    refute relevant continuousProtection = true ∧
    openFinding unanchored extByCombination = true ∧
    openFinding unanchored preservesByBurden = true ∧
    openFinding unanchored preservesByInterest = true ∧
    openFinding unanchored continuousProtection = true := by decide

theorem continuouslyProtectedMergerCanEndAtTheFirstEstablishedLoss :
    let m := mergerAtLaterReview
    let initialBurden := {claimNoThirdRight with claimSubjectToThirdPersonsRight := .yes}
    let lackOfBurden := {claimNoThirdRight with reviewedAt := m.reviewedAt}
    let lackOfInterest := {noInterest with reviewedAt := m.reviewedAt}
    let continued := mergerRules prior m initialBurden noInterest (some (.continuousProtection continuousMergerProtection))
    let loss := mergerRules prior m initialBurden noInterest (some (.lossOfProtection continuousMergerProtection lackOfBurden lackOfInterest))
    let interrupted := {continuousMergerProtection with atLeastOneApplicableProtectionThroughout := .unknown}
    let uncertainLoss := mergerRules prior m initialBurden noInterest (some (.lossOfProtection interrupted lackOfBurden lackOfInterest))
    support continued continuousProtection = true ∧
    refute loss extByCombination = true ∧
    support loss lostProtection = true ∧
    (loss.find? (·.id == lostProtection)).bind Branch.eventAt = tick m.reviewedAt ∧
    openFinding uncertainLoss lostProtection = true := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"PE-" ++ id, description, findings, prior.asOf.tick?, [], []⟩

def cases : List PackageCase := [
  demo "1252-FULL-PERFORMANCE" "Die Leistung tilgt vollständig die durch P45 gesicherte Forderung. Der Vollzahlungsbefund stammt aus § 362." [debtExtinctionRule prior fullyPaid],
  demo "1252-PARTIAL-REMAINDER" "Die Zahlung lässt einen von P45 weiterhin gesicherten Restbetrag bestehen." [debtExtinctionRule prior {fullyPaid with basis := .partialOnly .yes}],
  demo "1252-ASSIGNMENT-NO-EXTINCTION" "Dieselbe Forderung besteht nach ihrer Übertragung auf die Erwerberin fort." [debtExtinctionRule prior {fullyPaid with basis := .assignedOnly .yes}],
  demo "1252-UNPROVED-REMAINDER" "Die Aussage zum angeblichen Teilzahlungsrest trifft nicht zu. Ob die gesamte Sicherungsforderung erlosch, bleibt offen." [debtExtinctionRule prior {fullyPaid with basis := .partialOnly .no}],
  demo "1252-FOREIGN-PERFORMANCE" "Der vollständige Leistungsnachweis betrifft eine andere Forderung." [debtExtinctionRule prior {fullyPaid with basis := .performedToCreditor otherFullPayment}],
  demo "1252-CONFLICTING-TIME" "Der Erfüllungsbefund ordnet die vollständige Leistung einem anderen Tag zu." [debtExtinctionRule prior {fullyPaid with occurred := atDate 2 9}],
  demo "1253-RETURN-WITH-RESERVATION" "Tara überträgt den rechtlich relevanten Besitz an Ilay zurück. Sie erklärt die beanspruchte Fortdauer des Pfandrechts." (returnExtinctionRules prior actualReturn (some reserve)),
  demo "1253-RETURN-OWNER" "Die rechtlich wirksame Rückgabe geht an den für diese Sache festgestellten Eigentümer Yun." (returnExtinctionRules prior {actualReturn with recipient := "Yun", role := asOwner "Yun" returnedAt}),
  demo "1253-FOREIGN-RETURN-ROLE" "Der Rückgabeempfänger und der Empfänger im Eigentumsnachweis sind verschieden." (returnExtinctionRules prior {actualReturn with recipient := "Ren"}),
  demo "1253-PLEDGOR-IN-POSSESSION" "Der Verpfänder hat den geprüften Besitz. Die spätere Entscheidung zugunsten der Vermutung trifft keinen Feststellungszeitpunkt der tatsächlichen Rückgabe." (returnPresumptionRules prior possession (some noRebuttal)),
  demo "1253-THIRD-ACQUIRED-AFTER-ORIGIN" "Nach Entstehung des Pfandrechts erwirbt Ren den geprüften Besitz von Ilay. Die Verfahrensakte zum Gegenbeweis ist offen." (returnPresumptionRules prior thirdPossession),
  demo "1253-THIRD-ACQUIRED-BEFORE-ORIGIN" "Der Besitzübergang auf Ren ist bereits vor der Pfandentstehung belegt." (returnPresumptionRules prior {thirdPossession with origin := .thirdParty {tracedThird with predecessor := asPledgor (atDate 1 1), acquisition := atDate 1 1}}),
  demo "1253-THIRD-SAME-TIME-OPEN" "Besitzübergang und Pfandentstehung teilen eine Zeitmarke. Die rechtlich maßgebliche Reihenfolge ist offen." (returnPresumptionRules prior {thirdPossession with origin := .thirdParty {tracedThird with predecessor := asPledgor (atDate 1 2), acquisition := atDate 1 2}}),
  demo "1253-REBUTTED-PRESUMPTION" "Die Besitzherkunft trägt die Vermutung. Für genau diesen Besitzbefund ist rechtlich durchgreifender Gegenbeweis belegt." (returnPresumptionRules prior thirdPossession (some {noRebuttal with decisiveContraryProofForThisReturn := .yes})),
  demo "1254-PROTECTED-PARTIES" "Eine dauernde Einrede gegen P45 steht fest. Verpfänder und vom Verpfänder verschiedener Eigentümer sind nachgewiesen."
    [permanentDefenceReturnRule prior permanent (asPledgor permanent.assessedAt), permanentDefenceReturnRule prior permanent (asOwner "Yun" permanent.assessedAt)],
  demo "1254-ONLY-PERSONAL-DEFENCE" "Eine Einrede trifft nur die persönliche Forderung. Die Geltendmachung des Pfandrechts bleibt von dieser Einrede unberührt." [permanentDefenceReturnRule prior {permanent with effect := .againstPersonalDebtOnly .yes} (asPledgor permanent.assessedAt)],
  demo "1254-QUALIFICATION-OPEN" "Die Reichweite einer geltend gemachten Einrede ist rechtlich noch ungeklärt." [permanentDefenceReturnRule prior {permanent with effect := .unknown} (asOwner "Yun" permanent.assessedAt)],
  demo "1255-UNBURDENED" "Dem Eigentümer Yun geht Taras Aufgabeerklärung zu. Die vollständige Rechtsakte belegt keine Belastung des Pfandrechts." (waiverRules prior waiver anUnburdenedPledge),
  demo "1255-VALID-CONSENT" "Alma hält ein Unterpfandrecht an P45 und erklärt die nötige Zustimmung gegenüber dem Begünstigten." (waiverRules prior waiver burdened),
  demo "1255-WRONG-RECIPIENT" "Alma erklärt Zustimmung gegenüber einer Person, deren Begünstigtenstellung für diese Zustimmung ausdrücklich ausgeschlossen ist." (waiverRules prior waiver {burdened with consents := [{thirdConsent with addressee := "Dritter", legallyBeneficiaryOfThisConsent := .no}]}),
  demo "1255-MISSING-SECOND-CONSENT" "Die vollständige Akte belegt zwei Drittbelastungen. Ordnungsgemäß zugestimmt hat nur Alma." (waiverRules prior waiver {burdened with rights := [limitedRight, ⟨"Nachpfand C", "Ada", .yes⟩]}),
  demo "1255-UNRESOLVED-BURDEN-CLOSURE" "Der Inhaber erklärt die Aufgabe. Die Prüfung zur Vollständigkeit des Drittrechtsbestands steht noch aus." (waiverRules prior waiver {anUnburdenedPledge with completeRights := .no}),
  demo "1255-LATER-CONSENT" "Die abschließende Zustimmung geht nach Zugang der Aufgabeerklärung zu. Eine eigenständige Prüfung belegt ihre zeitlich rückbezogene Rechtswirkung." (waiverRules prior waiver {burdened with consents := [{thirdConsent with received := atDate 5 20}]} (.individuallyAssessed receivedWaiverAt .yes)),
  demo "1256-NO-PROTECTIONS" "Tara ist Eigentümerin geworden, während ihr dieselbe Pfandsicherheit zusteht. Rechtsakte und Rangprüfung schließen die beiden Schutzgründe aus." (mergerRules prior merger claimNoThirdRight noInterest),
  demo "1256-CLAIM-BURDEN" "Die mit P45 gesicherte Forderung ist rechtlich mit dem Recht eines Dritten belastet." (mergerRules prior merger {claimNoThirdRight with claimSubjectToThirdPersonsRight := .yes} noInterest),
  demo "1256-QUALIFYING-LEGAL-INTEREST" "Ein vorgelagerter Rang ist in dem bezeichneten Umfang nach dem geprüften Sachverhalt nur bei Fortgeltung der Pfandposition gewahrt." (mergerRules prior merger claimNoThirdRight interest),
  demo "1256-INTEREST-FOR-ANOTHER-EXTENT" "Das rechtliche Interesse betrifft einen anderen Teil der Sicherungsposition. Der konkret untersuchte Teil muss noch beurteilt werden." (mergerRules prior merger claimNoThirdRight {interest with scope := "anderer Teil"}),
  demo "1256-LATER-INTEREST-OPEN-AT-COINCIDENCE"
    "Beim Zusammenfallen am 10. Juni ist die Belastungsfreiheit der Forderung belegt. Ein rangwahrendes Interesse ist erst für den 11. Juli festgestellt. Ob es beim Zusammenfallen vorlag, ist offen."
    (mergerRules prior mergerAtLaterReview claimNoThirdRight {interest with reviewedAt := mergerAtLaterReview.reviewedAt}),
  demo "1256-CONTINUOUS-PROTECTION"
    "Beim Zusammenfallen am 10. Juni ist die gesicherte Forderung mit einem Drittrecht belastet. Für denselben Umfang und dieselbe Person ist der ununterbrochene Schutz bis zum 11. Juli nachgewiesen."
    (mergerRules prior mergerAtLaterReview {claimNoThirdRight with claimSubjectToThirdPersonsRight := .yes} noInterest
      (some (.continuousProtection continuousMergerProtection))),
  demo "1256-PROTECTION-ENDS-LATER"
    "Die Belastung der gesicherten Forderung schützt das Pfandrecht ab dem Zusammenfallen am 10. Juni bis unmittelbar vor dem 11. Juli. An diesem Tag fällt sie weg. Beim Wegfall liegt kein schutzwürdiges rechtliches Interesse vor."
    (mergerRules prior mergerAtLaterReview {claimNoThirdRight with claimSubjectToThirdPersonsRight := .yes} noInterest
      (some (.lossOfProtection continuousMergerProtection {claimNoThirdRight with reviewedAt := mergerAtLaterReview.reviewedAt}
        {noInterest with reviewedAt := mergerAtLaterReview.reviewedAt})))]

end Examples

def package : Package := ⟨"pledge-ending", "Erlöschen und Aufhebung des Pfandrechts §§ 1252–1256 BGB", Examples.cases⟩

end GermanLegalLean.BGB.PledgeEnding
