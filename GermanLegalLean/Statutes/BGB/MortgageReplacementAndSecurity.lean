import GermanLegalLean.Statutes.BGB.MortgageRealizationAndRedemption
import GermanLegalLean.Statutes.BGB.JointMortgageEffectsAndOwnerCharge

namespace GermanLegalLean.BGB.MortgageReplacementAndSecurity

open AvoidanceGrounds (Moment Observation)
open MortgageEstablishmentAndScope (ActiveSecurity MortgageRef Money)
open LandRegisterTransactions (AgreementFacts AffectedDisposition BurdensAssessment ProtectionFacts
  RegisterApplication RestrictionEvent ReleaseFacts Recipient)
open PerformanceBreach (Record Occurrence)

abbrev replacementOptionSource := "bgb.1180.1.1.replacement-of-secured-claim"
abbrev replacementEntrySource := "bgb.1180.1.2.agreement-and-registration-for-replacement"
abbrev replacementBindingSource := "bgb.1180.1.2.agreement-binding-before-registration"
abbrev replacementThirdRightsSource := "bgb.1180.1.2.third-rights-in-replacement"
abbrev replacementRestrictionSource := "bgb.1180.1.2.protection-against-intervening-disposition-restriction"
abbrev previousCreditorSource := "bgb.1180.2.1.previous-creditor-consent-on-different-claim-holder"
abbrev previousConsentRecipientSource := "bgb.1180.2.1.previous-creditor-consent-recipient"
abbrev previousConsentBindingSource := "bgb.1180.2.2.binding-effect-of-previous-creditor-consent"
abbrev previousConsentThirdRightsSource := "bgb.1180.2.2.corresponding-third-rights-for-previous-creditor-consent"
abbrev landSatisfactionSource := "bgb.1181.1.1.realized-parcel-satisfaction-extinguishes-mortgage"
abbrev releaseOthersSource := "bgb.1181.2.1.other-joint-parcels-released"
abbrev realizedAssetSource := "bgb.1181.3.1.proceeds-from-secured-objects-equated"
abbrev jointTransferSource := "bgb.1182.1.recourse-transfers-mortgage-on-other-parcel"
abbrev jointResidualSource := "bgb.1182.2.residual-creditor-not-prejudiced"
abbrev jointThirdRankSource := "bgb.1182.2.equal-or-lower-ranking-right-not-prejudiced"
abbrev cancellationOwnerSource := "bgb.1183.1.owner-consent-for-contractual-cancellation"
abbrev cancellationRecipientSource := "bgb.1183.2.owner-consent-to-registry-or-creditor"
abbrev cancellationIrrevocableSource := "bgb.1183.2.owner-consent-irrevocable"
abbrev securityBoundToClaimSource := "bgb.1184.1.1.security-right-depends-on-claim"
abbrev noRegisterProofSource := "bgb.1184.1.1.no-proof-of-claim-by-registry"
abbrev securityLabelSource := "bgb.1184.2.1.registry-must-designate-security-mortgage"
abbrev noSecurityLetterSource := "bgb.1185.1.1.security-mortgage-excludes-issue-of-letter"
abbrev securityExceptionsSource := "bgb.1185.2.1.specified-ordinary-mortgage-provisions-excluded"

private def premise (label : String) (value : Evidence) (refs : List String) : Guard := .fact label value refs
private def gap (label : String) (refs : List String) : Guard := premise label .unknown refs
private def exhaustive (label : String) (value : Evidence) (refs : List String) : Guard :=
  premise label (if value == .no then .unknown else value) refs
private def tick (o : Observation) : Option Tick := o.when?.bind Moment.tick?
private def sameMoment (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a
private def moneyText (a : Money) : String := s!"{a.units} {a.currencyUnit}"

private def branch (id : String) (sources : List String) (subject outcome : String) (guard : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id, sources.eraseDups, subject, outcome, guard, if guard.established then time else none⟩

private def relatedTimes (label : String) (refs : List String) (a b : Observation) (accept : Moment → Moment → Bool) : Guard :=
  match a, b with
  | .occurred x, .occurred y => .check label (accept x y)
  | .disputed, _ | _, .disputed => premise label .disputed refs
  | .absent, _ | _, .absent => premise label .no refs
  | _, _ => gap label refs

private def calendarAt (o : Observation) (t : Option Tick) (label : String) (refs : List String) : Guard :=
  match o, t with
  | .occurred date, some value => .check label (date.tick? == some value)
  | .disputed, _ => premise label .disputed refs
  | .absent, _ => .bottom
  | _, _ => gap label refs

structure SubstituteClaim where
  id : String
  creditor : String
  debtor : String
  qualifiedClaimForThisChange : Evidence := .unknown
  heldByThisCreditorAtCompletion : Evidence := .unknown
  deriving Repr

structure PriorCreditorConsent where
  id : String
  change : String
  previousClaim : String
  newClaim : String
  security : String
  creditor : String
  receivesAsBeneficiary : String
  declared : Observation := .unknown
  recipient : Recipient := .unknown
  legalBeneficiaryEstablished : Evidence := .unknown
  powerAndConsentOtherwiseEstablished : Evidence := .unknown
  continuesAtCompletion : Evidence := .unknown
  handedAuthorisation : Option LandRegisterTransactions.DeletionPermission := none
  directlyAffectedThirdRights : BurdensAssessment := {}
  deriving Repr

inductive ReplacementRestriction where
  | noRelevantRestriction (verified : Evidence)
  | intervening (application : Record RegisterApplication) (restriction : Record RestrictionEvent)
      (declarationCancelledBeforeRestriction : Evidence)
  | unknown | disputed
  deriving Repr

structure ClaimReplacement where
  existing : ActiveSecurity
  otherClaim : SubstituteClaim
  originalCreditor : String
  owner : String
  completion : Observation := .unknown
  legalRolesAtCompletion : Evidence := .unknown
  agreement : AgreementFacts
  thirdRights : BurdensAssessment := {}
  restriction : ReplacementRestriction := .unknown
  consent : Record PriorCreditorConsent := {}
  deriving Repr

def ClaimReplacement.scope (f : ClaimReplacement) : Guard :=
  let r := f.existing.mortgage
  let tx := f.agreement
  let refs := [replacementOptionSource, replacementEntrySource]
  .all [f.existing.guard,
    .check "Bezeichnete Ersatzforderung, tatsächlicher Gläubiger der bisherigen Hypothek und Eigentümer des Grundstücks sind bestimmt"
      (!f.otherClaim.id.isEmpty && f.otherClaim.id != r.securedClaim && !f.otherClaim.creditor.isEmpty &&
        !f.otherClaim.debtor.isEmpty && !f.owner.isEmpty && f.originalCreditor == r.creditor),
    .check "Dingliche Einigung über die Forderungsauswechslung erfasst dieselbe Hypothek, Eigentümer und neuen Forderungsgläubiger"
      (tx.operation == .changeContent r.id && tx.matter.parcel == r.land.id && tx.matter.holder == f.owner &&
        tx.matter.other == f.otherClaim.creditor),
    calendarAt (.occurred r.asOf) (some tx.matter.asOf) "Hypothekenprüfung und dingliche Verfahrensakte haben denselben Bezugspunkt" refs,
    premise "Die andere Forderung ist rechtlich für die bezeichnete Hypothek als Ersatzforderung geeignet"
      f.otherClaim.qualifiedClaimForThisChange refs]

private def PriorCreditorConsent.scope (a : PriorCreditorConsent) (f : ClaimReplacement) : Guard :=
  let r := f.existing.mortgage
  let refs := [previousCreditorSource, previousConsentRecipientSource]
  let beneficiary := match a.recipient with
    | .beneficiary _ => premise "Die bezeichnete Person ist durch diese Zustimmung rechtlich begünstigt" a.legalBeneficiaryEstablished refs
    | _ => .top
  .all [.check "Zustimmung stammt von der bisherigen Gläubigerperson und betrifft genau diesen Forderungswechsel"
      (!a.id.isEmpty && a.change == f.agreement.matter.id && a.previousClaim == r.securedClaim && a.newClaim == f.otherClaim.id &&
        a.security == r.id && a.creditor == f.originalCreditor),
    a.declared.seen r.asOf "Zustimmung des bisherigen Hypothekengläubigers ist erklärt" refs,
    a.recipient.allowed f.agreement.matter previousConsentRecipientSource (some a.receivesAsBeneficiary), beneficiary,
    premise "Der bisherige Gläubiger darf zustimmen und hat für den konkreten Wechsel wirksam zugestimmt"
      a.powerAndConsentOtherwiseEstablished refs]

private def PriorCreditorConsent.rights (a : PriorCreditorConsent) (f : ClaimReplacement) (atTime : Tick) : Guard :=
  let tx := f.agreement
  let context : AgreementFacts := {
    matter := { tx.matter with id := a.id, holder := a.creditor, other := a.receivesAsBeneficiary }
    operation := tx.operation }
  a.directlyAffectedThirdRights.clearedAt (.contentChange context) atTime

private def PriorCreditorConsent.bindsBeforeChange (a : PriorCreditorConsent) (f : ClaimReplacement) : Guard :=
  let refs := [previousConsentBindingSource]
  let tx := f.agreement
  let ofOffice := match a.recipient with
    | .registry office => .check "Zustimmung ist vor Vollzug gegenüber dem Grundbuchamt erklärt" (office == tx.matter.registry)
    | .unknown => gap "Erklärung der Zustimmung gegenüber dem Grundbuchamt" refs
    | .disputed => premise "Empfangsweg der Zustimmung ist streitig" .disputed refs
    | _ => .bottom
  let authorisation := match a.handedAuthorisation with
    | none => gap "Nach der GBO geeignete Bewilligung ist der rechtlich begünstigten Person überlassen" refs
    | some held => .all [held.observation.observed tx.matter.asOf "Überlassene GBO-gemäße Bewilligung" refs,
        .check "Bewilligung betrifft dieselbe Zustimmung, Hypothek und dieselbe begünstigte Person"
          (held.matter == a.id && held.right == a.security && held.giver == a.creditor && held.recipient == a.receivesAsBeneficiary),
        premise "Überlassung und Inhalt der Bewilligung entsprechen im geprüften Fall der GBO" held.compliesWithGBO refs,
        premise "Empfangende Person ist Begünstigte der Zustimmung" a.legalBeneficiaryEstablished refs]
  .all [a.scope f, .deny (tx.registeredAt tx.matter.asOf), .any [ofOffice, authorisation]]

private def PriorCreditorConsent.bindingTime (a : PriorCreditorConsent) : Option Tick := do
  let declared ← tick a.declared
  match a.recipient with
  | .registry _ => pure declared
  | _ => do
    let permission ← a.handedAuthorisation
    pure (max declared permission.observation.atTime)

private def ClaimReplacement.protection (f : ClaimReplacement) : Guard :=
  let tx := f.agreement
  let refs := [replacementRestrictionSource]
  match f.restriction with
  | .noRelevantRestriction verified => exhaustive "Einschlägige Verfügungsbeschränkung beim Forderungswechsel ist ausgeschlossen" verified refs
  | .intervening application restriction cancelled =>
    let protection : ProtectionFacts := ⟨.bilateral tx, application, restriction, cancelled⟩
    .all [(LandRegisterTransactions.dispositionProtectionRule protection).guard,
      match tick f.completion with
      | some atTime => restriction.guard "Beschränkung liegt vor Vollzug der Inhaltsänderung" refs (fun r =>
          .check "Die Beschränkung ist vor oder bei der konkret geprüften Änderung eingetreten" (r.observation.atTime ≤ atTime))
      | none => gap "Der maßgebliche Vollzug bleibt für die nachträgliche Beschränkung zeitlich zu bestimmen" refs]
  | .unknown => gap "Vorliegen einer für die Inhaltsänderung relevanten Verfügungsbeschränkung" refs
  | .disputed => premise "Verfügungsbeschränkung beim Forderungswechsel ist streitig" .disputed refs

private def ClaimReplacement.previousConsent (f : ClaimReplacement) : Guard :=
  if f.originalCreditor == f.otherClaim.creditor then .top else
  let refs := [previousCreditorSource, previousConsentThirdRightsSource]
  f.consent.guard "Zustimmung der bisherigen Gläubigerperson zum Forderungswechsel" refs (fun a => .all [
    a.scope f,
    relatedTimes "Zustimmung ist spätestens zum festgestellten Vollzug dieser Änderung erklärt"
      refs a.declared f.completion Moment.noLaterThan,
    premise "Die Zustimmung trägt im geprüften Fall den wirksamen Vollzug der Forderungsauswechslung" a.continuesAtCompletion refs,
    match tick f.completion with
    | some t => a.rights f t
    | none => gap "Drittzustimmungsprüfung zur Erklärung des bisherigen Gläubigers braucht den Vollzugszeitpunkt" refs])

def replacementRules (f : ClaimReplacement) : List (Branch String) :=
  let r := f.existing.mortgage
  let tx := f.agreement
  let refs := [replacementOptionSource, replacementEntrySource]
  let option := f.scope
  let concurrence := LandRegisterTransactions.concurrenceRule tx
  let content := LandRegisterTransactions.contentChangeWithThirdRightsRule tx f.thirdRights
  let changed := Guard.all [option, content.guard, f.protection,
    f.completion.seen r.asOf "Forderungsauswechslung ist als wirksamer Vollzug beobachtet" refs,
    calendarAt f.completion concurrence.eventAt "Wirksamkeitszeit gehört zu genau dieser Einigung und Eintragung" refs,
    premise "Eigentümer und die beteiligten Gläubiger haben die bezeichneten Rollen beim Wirksamwerden der Änderung"
      f.legalRolesAtCompletion refs,
    premise "Die neue Forderung steht bei Vollzug dem bezeichneten Gläubiger zu" f.otherClaim.heldByThisCreditorAtCompletion refs,
    f.previousConsent]
  let otherCreditor := Guard.check "Neue Forderung steht einem anderen als dem bisherigen Hypothekengläubiger zu"
    (f.otherClaim.creditor != f.originalCreditor)
  let previous := match f.consent.selected with | some c => tick c.declared | none => none
  [branch "1180-hypothec-may-secure-different-identified-claim" [replacementOptionSource] r.id
     "An die Stelle der bisherigen gesicherten Forderung kann die bestimmte andere Forderung gesetzt werden."
     option,
   branch "1180-new-claim-secured-after-effective-replacement" [replacementEntrySource, replacementThirdRightsSource] r.id
     s!"Die Hypothek sichert nach der wirksamen Inhaltsänderung die andere Forderung {f.otherClaim.id}."
     changed (tick f.completion),
   branch "1180-bilateral-agreement-binding-before-entry" [replacementBindingSource] r.id
     "Die dingliche Einigung über den Forderungswechsel ist nach den entsprechend geltenden Bindungsregeln bereits vor Eintragung verbindlich."
     (.all [option, .deny (tx.registeredAt tx.matter.asOf), LandRegisterTransactions.agreementBindingAt tx tx.matter.asOf]),
   branch "1180-bilateral-replacement-protected-against-later-restriction" [replacementRestrictionSource] r.id
     "Der Forderungswechsel ist unter den nachgewiesenen Voraussetzungen gegen die einschlägige spätere Verfügungsbeschränkung geschützt."
     (.all [option, f.protection, match f.restriction with | .intervening .. => .top | _ => .bottom]),
   branch "1180-previous-creditors-consent-required" [previousCreditorSource] r.id
     "Weil die andere Forderung einer anderen Gläubigerperson zusteht, ist die Zustimmung des bisherigen Hypothekengläubigers erforderlich."
     (.all [option, otherCreditor]),
   branch "1180-previous-creditors-consent-declared-to-qualified-recipient" [previousConsentRecipientSource] r.id
     "Die erforderliche Zustimmung des bisherigen Hypothekengläubigers ist dem zuständigen Grundbuchamt oder der rechtlich begünstigten Person gegenüber erklärt."
     (.all [option, otherCreditor, f.consent.guard "Dem richtigen Empfänger erklärte Zustimmung" [previousConsentRecipientSource] (·.scope f)]) previous,
   branch "1180-previous-creditors-consent-binding-before-entry" [previousConsentBindingSource] r.id
     "Die Zustimmung des bisherigen Hypothekengläubigers ist nach der entsprechenden Anwendung des § 875 Absatz 2 bereits vor Vollzug bindend."
     (.all [option, otherCreditor, f.consent.guard "Bindung an die Zustimmung" [previousConsentBindingSource] (·.bindsBeforeChange f)])
     (f.consent.selected.bind (·.bindingTime)),
   branch "1180-third-rights-cleared-for-previous-creditors-consent" [previousConsentThirdRightsSource] r.id
     "Für die Zustimmung des bisherigen Hypothekengläubigers sind die entsprechend maßgeblichen Drittzustimmungsfragen im belegten Umfang geklärt."
     (.all [option, otherCreditor, f.previousConsent]) (tick f.completion)]

open MortgageRealizationAndRedemption (RealizationObject)
open MortgageOnMultipleParcels (WholeMortgage ParcelSecurity)

structure RealizedSatisfaction where
  id : String
  security : ActiveSecurity
  claim : String
  recipientCreditor : String
  ownerAtLegallyRelevantRealization : String
  target : RealizationObject
  realized : Observation := .unknown
  satisfied : Observation := .unknown
  securedAmountBefore : Money
  creditedAmount : Money
  verifiedAmountsForThisRealization : Evidence := .unknown
  creditorActuallySatisfiedFromThisObject : Evidence := .unknown
  historicalOwnerLegallyEstablished : Evidence := .unknown
  deriving Repr

def RealizedSatisfaction.scope (f : RealizedSatisfaction) : Guard :=
  let m := f.security.mortgage
  let refs := [landSatisfactionSource, realizedAssetSource]
  .all [f.security.guard,
    .check "Realisierungserlös, Gläubiger, gesicherte Forderung und positiver Befriedigungsbetrag sind konkret zugeordnet"
      (!f.id.isEmpty && f.claim == m.securedClaim && f.recipientCreditor == m.creditor &&
        f.securedAmountBefore.positive && f.creditedAmount.positive &&
        f.securedAmountBefore.currencyUnit == f.creditedAmount.currencyUnit && f.creditedAmount.units ≤ f.securedAmountBefore.units),
    f.realized.seen m.asOf "Das Grundstück oder der konkret erfasste Haftungsgegenstand ist verwertet worden" refs,
    f.satisfied.seen m.asOf "Tatsächliche Befriedigung des Gläubigers im angegebenen Betrag ist beobachtet" refs,
    relatedTimes "Die Hypothek bestand spätestens bei der Verwertung" refs f.security.began f.realized Moment.noLaterThan,
    relatedTimes "Befriedigung ist Folge der vorgelagerten oder gleichzeitigen Verwertung" refs f.realized f.satisfied Moment.noLaterThan,
    f.target.coverage f.security f.realized,
    premise "Forderungsstand und tatsächlich aus dieser Verwertung bewirkter Befriedigungsbetrag sind rechtlich beziffert"
      f.verifiedAmountsForThisRealization refs,
    premise "Empfangene Befriedigung erfolgt aus genau der rechtlich erfassten Verwertung des Haftungsobjekts"
      f.creditorActuallySatisfiedFromThisObject refs]

def realizedExtinctionRules (f : RealizedSatisfaction) : List (Branch String) :=
  let m := f.security.mortgage
  let item := match f.target with
    | .chattel .. | .otherSecuredAsset .. => Guard.top
    | .parcel _ => .bottom
    | .unknown => gap "Befriedigung erfolgt möglicherweise aus einem anderen mit haftenden Gegenstand" [realizedAssetSource]
    | .disputed => premise "Befriedigungsweg ist streitig" .disputed [realizedAssetSource]
  let refs := match f.target with | .chattel .. | .otherSecuredAsset .. => [landSatisfactionSource, realizedAssetSource] | _ => [landSatisfactionSource]
  [branch "1181-mortgage-extinguished-in-realized-satisfaction-amount" refs m.id
      s!"Die Hypothek erlischt in Höhe der aus dem haftenden Gegenstand bewirkten Befriedigung von {moneyText f.creditedAmount}."
      f.scope (tick f.satisfied),
   branch "1181-satisfaction-from-qualified-other-object-treated-as-from-land" [realizedAssetSource] m.id
      "Die Befriedigung aus dem konkret haftenden anderen Gegenstand steht derjenigen aus dem Grundstück gleich."
      (.all [f.scope, item]) (tick f.satisfied)]

structure ExecutionRecourseEntry where
  satisfactionId : String
  group : String
  entitledOwner : String
  parcel : String
  mortgage : String
  result : MortgageOwnerSatisfaction.RegressPosition := .unknown
  deriving Repr

structure ExecutionAgainstJointMortgage where
  payment : RealizedSatisfaction
  group : WholeMortgage
  samePriorPortfolioAtTheRelevantRealization : Evidence := .unknown
  recourse : List ExecutionRecourseEntry := []
  deriving Repr

def ExecutionAgainstJointMortgage.scope (f : ExecutionAgainstJointMortgage) : Guard :=
  let p := f.payment
  let m := p.security.mortgage
  let w := f.group
  let refs := [releaseOthersSource]
  .all [p.scope, w.scope, w.containsParcel m.land.id releaseOthersSource,
    .check "Verwertete Hypothek gehört für dieselbe Forderung und denselben ursprünglichen Haftungsumfang zur Gesamthypothek"
      (p.claim == w.singleClaim && p.recipientCreditor == w.creditor && w.outstanding == p.securedAmountBefore &&
        (w.parcel m.land.id).any (fun row => row.security.mortgage.id == m.id)),
    relatedTimes "Die bei Verwertung maßgebliche frühere Zuordnung ist zeitlich nachgewiesen"
      refs (.occurred w.asOf) p.realized Moment.noLaterThan,
    premise "Grundstücksverband, einbezogene Hypotheken und noch nicht befriedigte Forderung galten beim Verwertungsvorgang"
      f.samePriorPortfolioAtTheRelevantRealization refs]

private def ExecutionAgainstJointMortgage.recourseFor (f : ExecutionAgainstJointMortgage) (other : ParcelSecurity) :
    MortgageOwnerSatisfaction.RegressPosition :=
  let m := other.security.mortgage
  let p := f.payment
  match f.recourse.filter (fun r => r.satisfactionId == p.id && r.group == f.group.id &&
    r.entitledOwner == p.ownerAtLegallyRelevantRealization && r.parcel == m.land.id && r.mortgage == m.id) with
  | [r] => r.result
  | [] => .unknown
  | _ => .disputed

private def ExecutionAgainstJointMortgage.recipientOfRecourse (f : ExecutionAgainstJointMortgage) (refs : List String) : Guard := .all [
  .check "Eigentümer des Grundstücks, aus dessen Haftungsbereich die Befriedigung erfolgt, ist konkret bezeichnet"
    !f.payment.ownerAtLegallyRelevantRealization.isEmpty,
  premise "Diese Person ist die für den Ersatzanspruch maßgebliche Eigentümerperson der verwerteten Grundstücksposition"
    f.payment.historicalOwnerLegallyEstablished refs]

private def ExecutionAgainstJointMortgage.otherParcel (f : ExecutionAgainstJointMortgage) (q : ParcelSecurity) : Guard :=
  let m := q.security.mortgage
  .all [q.scope f.group,
    .check "Die geprüfte Position ist die konkret zugeordnete Hypothek auf einem anderen Grundstück desselben Verbandes"
      (m.land.id != f.payment.security.mortgage.land.id && (f.group.parcel m.land.id).any
        (fun row => row.security.mortgage.id == m.id))]

private def ExecutionAgainstJointMortgage.recourseProved (f : ExecutionAgainstJointMortgage)
    (r : MortgageOwnerSatisfaction.RegressPosition) : Guard :=
  let refs := [jointTransferSource]
  let paid := f.payment.creditedAmount
  match r with
  | .recourse defendant value eligible established => .all [f.recipientOfRecourse refs,
      .check "Anspruchsgegner ist konkret bezeichnet und Ersatzbetrag bleibt im bezifferten Befriedigungsausschnitt"
        (!defendant.isEmpty && defendant != f.payment.ownerAtLegallyRelevantRealization &&
          value.positive && value.currencyUnit == paid.currencyUnit && value.units ≤ paid.units),
      premise "Ersatzanspruch richtet sich gegen den Eigentümer des anderen Grundstücks oder dessen relevanten Rechtsvorgänger" eligible refs,
      premise "Dieser konkrete Ersatzanspruch besteht aufgrund der Befriedigung aus dem erfassten Haftungsobjekt" established refs]
  | .noRecourse absent => .deny (exhaustive "Ersatz gegen andere Eigentümer und rechtlich einschlägige Rechtsvorgänger ist ausgeschlossen" absent refs)
  | .unknown => gap "Ersatzanspruch und Umfang bezüglich dieses anderen Grundstücks" refs
  | .disputed => premise "Ersatzanspruch bezüglich dieses anderen Grundstücks ist streitig" .disputed refs

private def ExecutionAgainstJointMortgage.recourseRuledOut (f : ExecutionAgainstJointMortgage)
    (r : MortgageOwnerSatisfaction.RegressPosition) : Guard :=
  let refs := [jointTransferSource]
  match r with
  | .noRecourse checked => exhaustive "Ersatz gegen Eigentümer und Rechtsvorgänger dieses Grundstücks ist ausdrücklich ausgeschlossen" checked refs
  | .recourse .. =>
    let proved := f.recourseProved r
    if proved.established then .bottom
    else if proved.premises.any (·.evidence == .disputed) then premise "Fremde Ersatzposition ist streitig" .disputed refs
    else gap "Ersatzanspruch ist rechtlich noch vollständig zu beurteilen" refs
  | .unknown => gap "Ersatzrechte zur Befriedigung aus diesem Grundstück sind noch zu prüfen" refs
  | .disputed => premise "Ausschluss der Ersatzposition ist streitig" .disputed refs

private def recoveredUnits (r : MortgageOwnerSatisfaction.RegressPosition) : Nat :=
  match r with | .recourse _ money _ _ => money.units | _ => 0

def releasedPortion (satisfied locallyTransferred : Nat) : Nat := satisfied - min satisfied locallyTransferred

theorem releasedAndTransferredPortionsSumToSatisfiedAmount (satisfied locallyTransferred : Nat) :
    releasedPortion satisfied locallyTransferred + min satisfied locallyTransferred = satisfied :=
  Nat.sub_add_cancel (Nat.min_le_left satisfied locallyTransferred)

def jointRealizationRules (f : ExecutionAgainstJointMortgage) : List (Branch String) :=
  (f.group.parcels.filter (fun p => p.security.mortgage.land.id != f.payment.security.mortgage.land.id)).flatMap fun q =>
    let m := q.security.mortgage
    let paid := f.payment.creditedAmount
    let r := f.recourseFor q
    let common := Guard.all [f.scope, f.otherParcel q]
    let retained := f.recourseProved r
    let release := Guard.any [f.recourseRuledOut r,
      .all [retained, .check "Im Befriedigungsausschnitt bleibt ein Teil ohne ersatzbedingten Erhalt der Hypothek"
        (0 < releasedPortion paid.units (recoveredUnits r))]]
    [branch "1181-other-parcel-released-in-satisfied-slice-outside-recourse" [releaseOthersSource, jointTransferSource] m.id
      s!"Das andere Grundstück wird in Höhe von {releasedPortion paid.units (recoveredUnits r)} {paid.currencyUnit} im befriedigten Ausschnitt frei."
      (.all [common, release]) (tick f.payment.satisfied),
     branch "1182-recourse-assigns-mortgage-on-other-parcel" [jointTransferSource] m.id
      s!"Im konkret bezifferten Ersatzumfang von {recoveredUnits r} {paid.currencyUnit} geht die Hypothek an dem anderen Grundstück auf {f.payment.ownerAtLegallyRelevantRealization} über."
      (.all [common, retained]) (tick f.payment.satisfied)]

inductive RelevantRank where
  | senior | equal | junior | unknown | disputed
  deriving Repr

structure EqualOrLowerRight where
  right : String
  holder : String
  parcel : String
  protectedMortgage : String
  relativeRank : RelevantRank := .unknown
  actualLandRightAtPursuit : Evidence := .unknown
  rankLegallyAssessedAtPursuit : Evidence := .unknown
  detrimentToThisRight : Evidence := .unknown
  deriving Repr

structure SubsequentRecoursePursuit where
  forSatisfaction : String
  mortgage : String
  claimant : String
  asserted : Observation := .unknown
  existingRetainedCreditorSlice : Evidence := .unknown
  detrimentToResidualCreditor : Evidence := .unknown
  third : Option EqualOrLowerRight := none
  deriving Repr

def recoursePriorityRules (f : ExecutionAgainstJointMortgage) (other : ParcelSecurity) (p : SubsequentRecoursePursuit) : List (Branch String) :=
  let m := other.security.mortgage
  let paid := f.payment
  let assessedRecourse := f.recourseFor other
  let refs := [jointResidualSource, jointThirdRankSource]
  let base := Guard.all [f.scope, f.otherParcel other, f.recourseProved assessedRecourse,
    .check "Geltendmachung durch Erwerber betrifft genau den zugeordneten Haftungsausschnitt an dem anderen Grundstück"
      (p.forSatisfaction == paid.id && p.mortgage == m.id && p.claimant == paid.ownerAtLegallyRelevantRealization),
    p.asserted.seen paid.security.mortgage.asOf "Geltendmachung der im Rückgriff erworbenen Hypothek ist beobachtet" refs,
    relatedTimes "Geltendmachung erfolgt frühestens beim Erwerb im Rückgriff" refs paid.satisfied p.asserted Moment.noLaterThan]
  let residual := Guard.all [.check "Der Gläubiger ist nur teilweise befriedigt"
      (paid.creditedAmount.units < paid.securedAmountBefore.units),
    premise "Der verbliebene Hypothekenanteil an gerade diesem Grundstück steht beim beurteilten Vorgang dem Gläubiger noch zu"
      p.existingRetainedCreditorSlice [jointResidualSource],
    premise "Die verfolgte Maßnahme verursacht den Nachteil gerade für diesen gesicherten Gläubigerrest"
      p.detrimentToResidualCreditor [jointResidualSource]]
  let ranking := match p.third with
    | none => gap "Konkretes gleich- oder nachrangiges Recht und seine Beeinträchtigung sind zu bestimmen" [jointThirdRankSource]
    | some row => .all [.check "Das geschützte andere Recht besteht an demselben Regressgrundstück und ist von der Hypothek unterscheidbar"
          (!row.right.isEmpty && !row.holder.isEmpty && row.right != m.id && row.parcel == m.land.id && row.protectedMortgage == m.id),
        premise "Dieses andere Recht belastet das Grundstück im Zeitpunkt der Geltendmachung" row.actualLandRightAtPursuit [jointThirdRankSource],
        premise "Rang ist für genau diese Geltendmachung rechtlich bestimmt" row.rankLegallyAssessedAtPursuit [jointThirdRankSource],
        match row.relativeRank with
        | .equal | .junior => .top
        | .senior => .bottom
        | .unknown => gap "Rang des anderen Rechts gegenüber der im Rückgriff erworbenen Hypothek" [jointThirdRankSource]
        | .disputed => premise "Rang des konkret betroffenen Drittrechts ist streitig" .disputed [jointThirdRankSource],
        premise "Gerade dieses gleich- oder nachrangige Recht erleidet durch die geprüfte Geltendmachung einen erheblichen Nachteil"
          row.detrimentToThisRight [jointThirdRankSource]]
  [branch "1182-recourse-mortgage-cannot-prejudice-residual-creditor" [jointResidualSource] m.id
      "Die bezeichnete Geltendmachung der übernommenen Hypothek ist zum festgestellten Nachteil des verbliebenen Gläubigeranteils ausgeschlossen."
      (.all [base, residual]) (tick p.asserted),
   branch "1182-recourse-mortgage-cannot-prejudice-equal-or-lower-right" [jointThirdRankSource] m.id
      "Die bezeichnete Geltendmachung der übernommenen Hypothek ist zum festgestellten Nachteil des gleich- oder nachrangigen Rechts ausgeschlossen."
      (.all [base, ranking]) (tick p.asserted)]

inductive OwnerCancellationRecipient where
  | registry (office : String)
  | creditor (person : String) (legallyHoldsThisMortgageWhenReceiving : Evidence)
  | other | unknown | disputed
  deriving Repr

structure OwnerCancellationConsent where
  release : String
  mortgage : String
  land : String
  owner : String
  received : Observation := .unknown
  recipient : OwnerCancellationRecipient := .unknown
  isOwnerWhenLegallyGivingConsent : Evidence := .unknown
  consentForThisScopeLegallyEffective : Evidence := .unknown
  deriving Repr

inductive CancellationEffectTime where
  | previouslyOrSimultaneouslyDeclared
  | laterConsent (retroactiveEffectLegallyEstablished : Evidence)
  | unknown | disputed
  deriving Repr

structure MortgageCancellation where
  security : ActiveSecurity
  release : ReleaseFacts
  ownerForConsent : String
  cancellationLegallyIntended : Evidence := .unknown
  consent : Record OwnerCancellationConsent := {}
  consentAppliesAtCompletion : Evidence := .unknown
  consentEffectTime : CancellationEffectTime := .unknown
  otherBurdens : BurdensAssessment := {}
  finalEffect : Observation := .unknown
  deriving Repr

def MortgageCancellation.scope (f : MortgageCancellation) : Guard :=
  let m := f.security.mortgage
  let tx := f.release
  let refs := [cancellationOwnerSource]
  .all [f.security.guard, tx.scope,
    .check "Rechtsgeschäftliche Aufhebung betrifft die identische Hypothek am Grundstück und dieselbe Gläubigerposition"
      (tx.right == m.id && tx.matter.parcel == m.land.id && tx.matter.holder == m.creditor && !f.ownerForConsent.isEmpty),
    calendarAt (.occurred m.asOf) (some tx.matter.asOf) "Aufhebungsakte und Hypothekenfall beziehen sich auf dieselbe Bewertungszeit" refs,
    premise "Der rechtlich geprüfte Vorgang ist eine Aufhebung der Hypothek durch Rechtsgeschäft"
      f.cancellationLegallyIntended refs]

private def OwnerCancellationConsent.scope (a : OwnerCancellationConsent) (f : MortgageCancellation) : Guard :=
  let m := f.security.mortgage
  let r := f.release
  let refs := [cancellationOwnerSource, cancellationRecipientSource]
  .all [.check "Zustimmung betrifft dieselbe Aufhebungserklärung und dasselbe Grundstück"
      (a.release == r.matter.id && a.mortgage == m.id && a.land == m.land.id && a.owner == f.ownerForConsent),
    a.received.seen m.asOf "Eigentümerzustimmung ist für diesen Vorgang erklärt" refs,
    premise "Dieselbe Person ist bei Abgabe der maßgeblichen Zustimmung Eigentümer des Grundstücks"
      a.isOwnerWhenLegallyGivingConsent refs,
    premise "Die tatsächlich abgegebene Erklärung stimmt der Aufhebung in gerade diesem Umfang wirksam zu"
      a.consentForThisScopeLegallyEffective refs,
    match a.recipient with
    | .registry office => .check "Empfänger ist das zuständige Grundbuchamt" (office == r.matter.registry)
    | .creditor person entitled => .all [.check "Empfänger der Eigentümerzustimmung ist konkret bezeichnet" !person.isEmpty,
        premise "Der benannte Empfänger ist bei Zugang Gläubiger der konkret aufzuhebenden Hypothek" entitled refs]
    | .other => .bottom
    | .unknown => gap "Zustimmung ist gegenüber dem Grundbuchamt oder gegenüber dem Hypothekengläubiger zu erklären" refs
    | .disputed => premise "Gesetzlich zulässiger Zustimmungsempfänger ist streitig" .disputed refs]

private def MortgageCancellation.consentTiming (f : MortgageCancellation) (a : OwnerCancellationConsent) : Guard :=
  let refs := [cancellationOwnerSource]
  match f.consentEffectTime with
  | .previouslyOrSimultaneouslyDeclared => relatedTimes "Eigentümer stimmt bis zum Vollzug der Aufhebung zu" refs
      a.received f.finalEffect Moment.noLaterThan
  | .laterConsent verified => .all [relatedTimes "Zeitpunkt späterer Zustimmung bleibt von ihrem belegten rückwirkenden Bezugspunkt getrennt"
      refs f.finalEffect a.received (fun earlier later => earlier.noLaterThan later && !later.noLaterThan earlier),
      premise "Spätere Zustimmung wirkt rechtlich auf den ausgewiesenen Zeitpunkt des Aufhebungsvorgangs zurück" verified refs]
  | .unknown => gap "Zeitliches Verhältnis von Zustimmung und Wirksamkeit der Aufhebung" refs
  | .disputed => premise "Zeitliche Wirkung der Zustimmung des Eigentümers ist streitig" .disputed refs

def cancellationRules (f : MortgageCancellation) : List (Branch String) :=
  let m := f.security.mortgage
  let refs := [cancellationOwnerSource, cancellationRecipientSource, cancellationIrrevocableSource]
  let stage := f.scope
  let consent := f.consent.guard "Tatsächlich erklärte Zustimmung des zum Vorgang berechtigten Eigentümers" refs (·.scope f)
  let declaredAt := f.consent.selected.bind (fun a => tick a.received)
  let released := LandRegisterTransactions.releaseWithThirdRightsRule f.release f.otherBurdens
  let completed := Guard.all [stage, released.guard, consent,
    f.finalEffect.seen m.asOf "Rechtswirksam werdende Aufhebung ist zeitlich zugeordnet" refs,
    calendarAt f.finalEffect released.eventAt "Wirksamkeitszeit betrifft dieselbe durch Löschung vollzogene Aufhebung" refs,
    f.consent.guard "Zeitliche Zuordnung der rechtlich wirksamen Eigentümerzustimmung" refs (f.consentTiming),
    premise "Zustimmung erfasst die im Vollzug maßgebliche Eigentümerstellung und den rechtlich betroffenen Umfang"
      f.consentAppliesAtCompletion refs]
  [branch "1183-cancellation-requires-owners-consent" [cancellationOwnerSource] m.id
      "Die rechtsgeschäftliche Aufhebung dieser Hypothek setzt die Zustimmung des Eigentümers voraus." stage,
   branch "1183-owner-consent-declared-to-registry-or-mortgage-creditor" [cancellationRecipientSource] m.id
      "Der Eigentümer hat die Zustimmung dem zuständigen Grundbuchamt oder dem für diese Hypothek berechtigten Gläubiger erklärt."
      (.all [stage, consent]) declaredAt,
   branch "1183-effective-owners-consent-irrevocable" [cancellationIrrevocableSource] m.id
      "Die konkret wirksam erteilte Eigentümerzustimmung zur Aufhebung ist unwiderruflich."
      (.all [stage, consent]) declaredAt,
   branch "1183-cancellation-completed-with-owners-consent" (cancellationOwnerSource :: [LandRegisterTransactions.releaseSource]) m.id
      "Diese Hypothek ist durch wirksame Aufhebungserklärung und Löschung mit der erforderlichen Eigentümerzustimmung aufgehoben."
      completed (tick f.finalEffect)]

structure SecurityMortgageDesignation where
  mortgage : String
  land : String
  registeredHolder : String
  registry : String
  entered : Observation := .unknown
  designatedAsSecurityMortgage : Evidence := .unknown
  unrelatedOrAmbiguousDesignationExcluded : Evidence := .unknown
  deriving Repr

structure SecurityMortgageCase where
  mortgage : MortgageRef
  registry : String
  designation : Record SecurityMortgageDesignation := {}
  mortgageBasisIndependentlyEstablished : Evidence := .unknown
  alteredKindEffectivelyEstablished : Evidence := .unknown
  deriving Repr

private def SecurityMortgageCase.base (f : SecurityMortgageCase) : Guard :=
  let m := f.mortgage
  let refs := [securityBoundToClaimSource]
  .all [m.guard, .check "Grundbuchamt der Sicherungshypothek ist bestimmt" !f.registry.isEmpty,
    premise "Die bezeichnete Hypothekenbestellung ist im übrigen sachlich und rechtlich einschlägig"
      f.mortgageBasisIndependentlyEstablished refs]

def SecurityMortgageCase.labelGuard (f : SecurityMortgageCase) : Guard :=
  let m := f.mortgage
  let refs := [securityLabelSource]
  .all [m.guard, f.designation.guard "Bezeichnung als Sicherungshypothek im Grundbuch" refs fun r => .all [
    .check "Grundbuchbezeichnung erfasst dieselbe Hypothek am selben Grundstück, das richtige Amt und eine bestimmte eingetragene Gläubigerperson"
      (r.mortgage == m.id && r.land == m.land.id && r.registry == f.registry && !r.registeredHolder.isEmpty),
    r.entered.seen m.asOf "Tatsächliche Eintragung der konkret bezeichneten Hypothekenart" refs,
    premise "Der Eintrag weist diese Position rechtlich als Sicherungshypothek aus" r.designatedAsSecurityMortgage refs,
    premise "Eintragung benennt nach rechtlicher Prüfung diese Hypothekenart eindeutig" r.unrelatedOrAmbiguousDesignationExcluded refs]]

def SecurityMortgageCase.scope (f : SecurityMortgageCase) : Guard :=
  .all [f.base, f.labelGuard,
    premise "Die gesetzlich bezeichnete Abhängigkeit von der Forderung ist als besondere Hypothekenart wirksam bestellt"
      f.alteredKindEffectivelyEstablished [securityBoundToClaimSource]]

def SecurityMortgageCase.regime (f : SecurityMortgageCase) : MortgageDefensesAndRegister.MortgageRegime :=
  let result := f.scope
  if result.established then .securityMortgage
  else if result.premises.any (·.evidence == .disputed) then .disputed else .unknown

def SecurityMortgageCase.asRegisterMortgage (f : SecurityMortgageCase) : MortgageDefensesAndRegister.RegisterMortgage :=
  ⟨f.mortgage, f.registry, f.regime⟩

inductive ClaimProofBasis where
  | registerAlone
  | independent (document : String) (claimAndExtentActuallyProven : Evidence)
  | unknown | disputed
  deriving Repr

structure SecurityClaimProof where
  mortgage : String
  claim : String
  assertingCreditor : String
  attempted : Observation := .unknown
  claimantLegitimatelyThisCreditor : Evidence := .unknown
  basis : ClaimProofBasis := .unknown
  deriving Repr

def securityClaimProofRules (f : SecurityMortgageCase) (p : SecurityClaimProof) : List (Branch String) :=
  let m := f.mortgage
  let refs := [securityBoundToClaimSource, noRegisterProofSource]
  let scope := Guard.all [f.scope,
    .check "Beweisfrage betrifft genau die gesicherte Forderung und die rechtlich benannte Gläubigerperson"
      (p.mortgage == m.id && p.claim == m.securedClaim && !p.assertingCreditor.isEmpty),
    p.attempted.seen m.asOf "Beweisantritt zur konkreten gesicherten Forderung ist beobachtet" refs,
    premise "Der Anspruchsteller ist für diesen Vorgang der Gläubiger der Sicherungshypothek"
      p.claimantLegitimatelyThisCreditor refs]
  let fromRegister := match p.basis with
    | .registerAlone => Guard.top
    | .independent .. => .bottom
    | .unknown => gap "Der Gläubiger stützt den behaupteten Forderungsbeweis allein auf die Eintragung" refs
    | .disputed => premise "Behauptete Beweisgrundlage ist streitig" .disputed refs
  let genuine := match p.basis with
    | .independent doc checked => Guard.all [.check "Eigenständiges konkretes Beweismittel ist benannt" !doc.isEmpty,
        premise "Die eigenständige Prüfung belegt Bestand und Umfang dieser Forderung" checked refs]
    | .registerAlone => .bottom
    | .unknown => gap "Eigenständiger Forderungsnachweis für den geltend gemachten Anspruch" refs
    | .disputed => premise "Eigenständiger Forderungsbeweis ist streitig" .disputed refs
  [branch "1184-register-entry-cannot-prove-claim" [noRegisterProofSource] m.id
      "Der Gläubiger kann sich mit diesem Beweisantritt für den Bestand der Forderung nicht auf die Eintragung der Sicherungshypothek berufen."
      (.all [scope, fromRegister]) (tick p.attempted),
   branch "1184-independently-established-secured-claim" [securityBoundToClaimSource] m.id
      "Die Rechtsposition aus der Sicherungshypothek richtet sich nach der in Bestand und Umfang eigenständig belegten Forderung."
      (.all [scope, genuine]) (tick p.attempted)]

inductive ExcludedMortgageProvision where
  | goodFaithUnder1138 | registrationObjectionUnder1139 | noticeUnder1141 | protectionUnder1156
  deriving Repr, BEq

def ExcludedMortgageProvision.number : ExcludedMortgageProvision → String
  | .goodFaithUnder1138 => "1138" | .registrationObjectionUnder1139 => "1139"
  | .noticeUnder1141 => "1141" | .protectionUnder1156 => "1156"

def securityMortgageRules (f : SecurityMortgageCase) : List (Branch String) :=
  let m := f.mortgage
  let entered := f.designation.selected.bind (fun d => tick d.entered)
  [branch "1184-a-security-mortgage-may-be-constituted" [securityBoundToClaimSource] m.id
      "Die Hypothek kann in der besonderen gesetzlich von der Forderung abhängigen Form der Sicherungshypothek bestellt werden."
      f.base,
   branch "1184-registry-designates-security-mortgage" [securityLabelSource] m.id
      "Die konkrete Hypothek ist im Grundbuch als Sicherungshypothek bezeichnet."
      f.labelGuard entered,
   branch "1184-creditors-security-right-depends-on-claim" [securityBoundToClaimSource] m.id
      "Die Rechte des Gläubigers aus der so bestellten Sicherungshypothek bestimmen sich nur nach der Forderung."
      f.scope entered,
   branch "1184-creditor-may-not-prove-claim-by-registry" [noRegisterProofSource] m.id
      "Bei dieser Sicherungshypothek kann sich der Gläubiger zum Beweis der Forderung nicht auf die Eintragung berufen."
      f.scope entered,
   branch "1185-security-mortgage-excludes-issue-of-letter" [noSecurityLetterSource] m.id
      "Bei dieser Sicherungshypothek ist die Erteilung des Hypothekenbriefs gesetzlich ausgeschlossen."
      f.scope entered] ++
  ([ExcludedMortgageProvision.goodFaithUnder1138, .registrationObjectionUnder1139, .noticeUnder1141, .protectionUnder1156].map fun p =>
    branch ("1185-ordinary-section-" ++ p.number ++ "-does-not-apply") [securityExceptionsSource] m.id
      s!"§ {p.number} findet auf die konkret geprüfte Sicherungshypothek keine Anwendung."
      f.scope entered)

private def day (mo : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip 2028 mo d, 0⟩
private def happened (mo : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Observation := .occurred (day mo d)
private def stamp (when : Moment) : Tick := when.tick?.getD 0
private def act (name : String) (when : Moment) : Occurrence := ⟨name, stamp when, .yes⟩
private def saved (a : α) : Record α := ⟨some a, .yes⟩
private def cents (n : Nat) : Money := ⟨n, "EUR-Cent"⟩
private def pick (rules : List (Branch String)) (id subject : String) : Option (Branch String) :=
  rules.find? fun b => b.id == id && b.subject == subject
private def has (rules : List (Branch String)) (id subject : String) : Bool := ((pick rules id subject).map (·.supported)).getD false
private def refutes (rules : List (Branch String)) (id subject : String) : Bool := ((pick rules id subject).map (·.guard.established false)).getD false
private def isOpen (rules : List (Branch String)) (id subject : String) : Bool :=
  ((pick rules id subject).map (fun b => !b.supported && !(b.guard.established false))).getD false
private def effect (rules : List (Branch String)) (id subject : String) : Option Tick := (pick rules id subject).bind (·.eventAt)

private def now := day 8 20
private def oldCreditor := "Altbank"
private def newCreditor := "Kreditbank"
private def owner := "Rita"
private def reg := "Grundbuchamt G"
private def initial := happened 1 4
private def aMortgage : MortgageRef := ⟨"Hypothek A", ⟨"Grundstück A", .land⟩, owner, oldCreditor, "Forderung F1", .yes, now⟩
private def bMortgage : MortgageRef := ⟨"Hypothek B", ⟨"Grundstück B", .land⟩, "Piet", oldCreditor, aMortgage.securedClaim, .yes, now⟩
private def cMortgage : MortgageRef := ⟨"Hypothek C", ⟨"Grundstück C", .land⟩, "Ari", oldCreditor, aMortgage.securedClaim, .yes, now⟩
private def active (m : MortgageRef) : ActiveSecurity := ⟨m, initial, .yes, .yes⟩
private def aSecurity := active aMortgage
private def noThird : BurdensAssessment := ⟨[], .yes⟩
private def changeId := "Inhaltsänderung W"
private def substitution (creditor : String) : AgreementFacts :=
  let matter : LandRegisterTransactions.Matter := ⟨changeId, aMortgage.land.id, owner, creditor, reg, .yes, stamp now⟩
  { matter, operation := .changeContent aMortgage.id
    agreement := saved ⟨act "Einigung über andere Forderung" (day 5 1), matter.id, .changeContent aMortgage.id, owner, creditor, .yes, .yes⟩
    registration := saved ⟨act "Inhaltsänderung im Register" (day 5 22), matter.id, reg, .entry, .yes⟩
    formEvidence := [{ observation := act "Notarielle Beurkundung" (day 5 2), matter := matter.id, mode := .notarized, legalFormVerified := .yes }]
    formsComplete := .yes, statuteOtherwiseProvides := .no, agreementContinuingAtCompletion := .yes }
private def sameCreditor : ClaimReplacement :=
  ⟨aSecurity, ⟨"Forderung F2", oldCreditor, "Kurt", .yes, .yes⟩, oldCreditor, owner, happened 5 22, .yes,
    substitution oldCreditor, noThird, .noRelevantRestriction .yes, ⟨none, .yes⟩⟩
private def priorConsent : PriorCreditorConsent :=
  ⟨"Zustimmung Z", changeId, aMortgage.securedClaim, sameCreditor.otherClaim.id, aMortgage.id, oldCreditor, newCreditor,
    happened 4 25, .registry reg, .yes, .yes, .yes, none, noThird⟩
private def changedCreditor : ClaimReplacement := { sameCreditor with
  otherClaim := { sameCreditor.otherClaim with creditor := newCreditor }
  agreement := substitution newCreditor
  consent := saved priorConsent }
private def missingConsent := { changedCreditor with consent := ⟨none, .yes⟩ }
private def noEntry := { changedCreditor with
  agreement := { (substitution newCreditor) with registration := ⟨none, .yes⟩ }
  completion := .absent }
private def permission : LandRegisterTransactions.DeletionPermission :=
  ⟨act "Überlassene Eintragungsbewilligung" (day 4 27), priorConsent.id, aMortgage.id, oldCreditor, newCreditor, .yes⟩
private def bindingThroughPermission := { noEntry with consent := saved { priorConsent with
  recipient := .beneficiary newCreditor
  handedAuthorisation := some permission } }
private def scopedBurden : LandRegisterTransactions.ThirdBurden := {
  right := "Pfandrecht D", holder := "Dina", position := .directlyOnRight, burdenExistsForThisDisposition := .yes
  consent := ⟨none, .yes⟩ }
private def prevConsentBurden := { changedCreditor with consent := saved { priorConsent with
  directlyAffectedThirdRights := ⟨[scopedBurden], .yes⟩ } }
private def consentOfThird : LandRegisterTransactions.ThirdPartyDeclaration :=
  ⟨act "Drittzustimmung zur Zustimmung" (day 4 24), priorConsent.id, scopedBurden.right, scopedBurden.holder, .registry reg, .yes⟩
private def previousAndThirdConsent := { changedCreditor with consent := saved { priorConsent with
  directlyAffectedThirdRights := ⟨[{ scopedBurden with consent := saved consentOfThird }], .yes⟩ } }
private def mainChangeBurden := { changedCreditor with thirdRights := ⟨[scopedBurden], .yes⟩ }
private def regApplication : RegisterApplication := ⟨act "Antrag vor Beschränkung" (day 5 4), changeId, reg, .entry, .yes⟩
private def restriction : RestrictionEvent := ⟨act "Beschränkung" (day 5 6), changeId, owner, .yes⟩
private def protectedChange : ClaimReplacement := { changedCreditor with
  restriction := .intervening (saved regApplication) (saved restriction) .no }
private def lateApplication : ClaimReplacement := { changedCreditor with
  restriction := .intervening (saved { regApplication with observation := act "Verspäteter Antrag" (day 5 7) }) (saved restriction) .no }

private def paid : RealizedSatisfaction := ⟨"Verwertung V", aSecurity, aMortgage.securedClaim, oldCreditor, owner,
  .parcel aMortgage.land.id, happened 6 1, happened 6 20, cents 10000, cents 4000, .yes, .yes, .yes⟩
private def assetProceeds : RealizedSatisfaction := { paid with target := .otherSecuredAsset "Gesicherter Verwertungsgegenstand K" .yes }
private def beforeExecution := day 5 30
private def groupId := "Gesamthypothek G"
private def priorParcel (m : MortgageRef) : ParcelSecurity := ⟨active { m with asOf := beforeExecution }, groupId, .yes⟩
private def priorA := priorParcel aMortgage
private def priorB := priorParcel bMortgage
private def priorC := priorParcel cMortgage
private def stock : WholeMortgage := ⟨groupId, oldCreditor, aMortgage.securedClaim, beforeExecution, cents 10000, .yes,
  [priorA, priorB, priorC], .yes⟩
private def recourseB : ExecutionRecourseEntry := ⟨paid.id, groupId, owner, bMortgage.land.id, bMortgage.id,
  .recourse "Voreigentümerin U" (cents 1800) .yes .yes⟩
private def noneC : ExecutionRecourseEntry := ⟨paid.id, groupId, owner, cMortgage.land.id, cMortgage.id, .noRecourse .yes⟩
private def jointRealization : ExecutionAgainstJointMortgage := ⟨paid, stock, .yes, [recourseB, noneC]⟩
private def juniorRight : EqualOrLowerRight :=
  ⟨"Nachrangige Dienstbarkeit", "Elis", bMortgage.land.id, bMortgage.id, .junior, .yes, .yes, .yes⟩
private def pursued : SubsequentRecoursePursuit :=
  ⟨paid.id, bMortgage.id, owner, happened 6 24, .yes, .yes, some juniorRight⟩
private def fullyRealized : ExecutionAgainstJointMortgage := { jointRealization with payment := { paid with creditedAmount := cents 10000 } }
private def foreignRecourse : ExecutionAgainstJointMortgage := { jointRealization with recourse := [{ recourseB with satisfactionId := "Fremde Verwertung" }, noneC] }

private def releaseMatter : LandRegisterTransactions.Matter := ⟨"Aufhebung A", aMortgage.land.id, oldCreditor, owner, reg, .yes, stamp now⟩
private def release : ReleaseFacts :=
  { matter := releaseMatter, right := aMortgage.id
    declaration := saved ⟨act "Aufgabeerklärung" (day 3 26), releaseMatter.id, aMortgage.id, oldCreditor, .registry reg, .yes, .yes⟩
    deletion := saved ⟨act "Löschung" (day 4 14), releaseMatter.id, reg, .deletion, .yes⟩
    statuteOtherwiseProvides := .no, declarationContinuingAtCompletion := .yes }
private def ownerConsent : OwnerCancellationConsent := ⟨releaseMatter.id, aMortgage.id, aMortgage.land.id, owner,
  happened 4 3, .creditor oldCreditor .yes, .yes, .yes⟩
private def cancellation : MortgageCancellation := ⟨aSecurity, release, owner, .yes, saved ownerConsent, .yes,
  .previouslyOrSimultaneouslyDeclared, noThird, happened 4 14⟩
private def subsequentConsent : MortgageCancellation := { cancellation with
  consent := saved { ownerConsent with received := happened 5 12 }
  consentEffectTime := .laterConsent .yes }
private def designation : SecurityMortgageDesignation := ⟨aMortgage.id, aMortgage.land.id, oldCreditor, reg, initial, .yes, .yes⟩
private def signedSecurity : SecurityMortgageCase := ⟨aMortgage, reg, saved designation, .yes, .yes⟩
private def registryProof : SecurityClaimProof := ⟨aMortgage.id, aMortgage.securedClaim, oldCreditor, happened 7 11, .yes, .registerAlone⟩
private def evidenceOfClaim : SecurityClaimProof := { registryProof with basis := .independent "Vollständig geprüfter Darlehensnachweis" .yes }
private def loanObjection : MortgageDefensesAndRegister.LoanObjectionCase :=
  ⟨signedSecurity.asRegisterMortgage, .yes, .yes, initial, .yes, .other, [],
    ⟨"Antrag A", aMortgage.id, aMortgage.securedClaim, aMortgage.land.id, owner, reg, happened 1 7, .yes, .yes, .yes⟩,
    ⟨"Widerspruch W", "Antrag A", aMortgage.id, aMortgage.securedClaim, reg, happened 1 9, .yes⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem claimReplacementRequiresEntryAndDistinguishesCreditorChange :
    has (replacementRules sameCreditor) "1180-new-claim-secured-after-effective-replacement" aMortgage.id = true ∧
    has (replacementRules changedCreditor) "1180-new-claim-secured-after-effective-replacement" aMortgage.id = true ∧
    refutes (replacementRules missingConsent) "1180-new-claim-secured-after-effective-replacement" aMortgage.id = true ∧
    refutes (replacementRules noEntry) "1180-new-claim-secured-after-effective-replacement" aMortgage.id = true ∧
    has (replacementRules noEntry) "1180-previous-creditors-consent-binding-before-entry" aMortgage.id = true ∧
    effect (replacementRules bindingThroughPermission) "1180-previous-creditors-consent-binding-before-entry" aMortgage.id = (day 4 27).tick? := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  apply eq_of_beq
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem replacementChecksBothEncumbrancePathsAndLaterRestriction :
    has (replacementRules protectedChange) "1180-new-claim-secured-after-effective-replacement" aMortgage.id = true ∧
    refutes (replacementRules lateApplication) "1180-new-claim-secured-after-effective-replacement" aMortgage.id = true ∧
    refutes (replacementRules prevConsentBurden) "1180-new-claim-secured-after-effective-replacement" aMortgage.id = true ∧
    refutes (replacementRules mainChangeBurden) "1180-new-claim-secured-after-effective-replacement" aMortgage.id = true ∧
    has (replacementRules previousAndThirdConsent) "1180-new-claim-secured-after-effective-replacement" aMortgage.id = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem satisfactionIsSeparateFromRealizationAndQualifiedAssetProducesEquivalentEffect :
    effect (realizedExtinctionRules paid) "1181-mortgage-extinguished-in-realized-satisfaction-amount" aMortgage.id = (day 6 20).tick? ∧
    refutes (realizedExtinctionRules { paid with satisfied := .absent }) "1181-mortgage-extinguished-in-realized-satisfaction-amount" aMortgage.id = true ∧
    has (realizedExtinctionRules assetProceeds) "1181-satisfaction-from-qualified-other-object-treated-as-from-land" aMortgage.id = true ∧
    isOpen (realizedExtinctionRules { assetProceeds with target := .otherSecuredAsset "Gegenstand mit offener Zuordnung" .unknown })
      "1181-mortgage-extinguished-in-realized-satisfaction-amount" aMortgage.id = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem jointExtinctionRetainsProvenRecourseAndProtectsSeparateRankInterests :
    has (jointRealizationRules jointRealization) "1182-recourse-assigns-mortgage-on-other-parcel" bMortgage.id = true ∧
    has (jointRealizationRules jointRealization) "1181-other-parcel-released-in-satisfied-slice-outside-recourse" bMortgage.id = true ∧
    has (jointRealizationRules jointRealization) "1181-other-parcel-released-in-satisfied-slice-outside-recourse" cMortgage.id = true ∧
    isOpen (jointRealizationRules foreignRecourse) "1182-recourse-assigns-mortgage-on-other-parcel" bMortgage.id = true ∧
    has (recoursePriorityRules jointRealization priorB pursued) "1182-recourse-mortgage-cannot-prejudice-residual-creditor" bMortgage.id = true ∧
    refutes (recoursePriorityRules fullyRealized priorB pursued) "1182-recourse-mortgage-cannot-prejudice-residual-creditor" bMortgage.id = true ∧
    has (recoursePriorityRules fullyRealized priorB pursued) "1182-recourse-mortgage-cannot-prejudice-equal-or-lower-right" bMortgage.id = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem cancellationNeedsOwnerConsentEvenAfterRegisterDeletion :
    has (cancellationRules cancellation) "1183-cancellation-completed-with-owners-consent" aMortgage.id = true ∧
    has (cancellationRules cancellation) "1183-effective-owners-consent-irrevocable" aMortgage.id = true ∧
    refutes (cancellationRules { cancellation with consent := ⟨none, .yes⟩ }) "1183-cancellation-completed-with-owners-consent" aMortgage.id = true ∧
    refutes (cancellationRules { cancellation with consent := saved { ownerConsent with recipient := .other } })
      "1183-cancellation-completed-with-owners-consent" aMortgage.id = true ∧
    effect (cancellationRules subsequentConsent) "1183-cancellation-completed-with-owners-consent" aMortgage.id = (day 4 14).tick? ∧
    effect (cancellationRules subsequentConsent) "1183-effective-owners-consent-irrevocable" aMortgage.id = (day 5 12).tick? := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem securityMortgageRequiresCorrectDesignationAndIndependentProofOfClaim :
    has (securityMortgageRules signedSecurity) "1184-registry-designates-security-mortgage" aMortgage.id = true ∧
    has (securityClaimProofRules signedSecurity registryProof) "1184-register-entry-cannot-prove-claim" aMortgage.id = true ∧
    has (securityClaimProofRules signedSecurity evidenceOfClaim) "1184-independently-established-secured-claim" aMortgage.id = true ∧
    has (securityMortgageRules signedSecurity) "1185-security-mortgage-excludes-issue-of-letter" aMortgage.id = true ∧
    has (securityMortgageRules signedSecurity) "1185-ordinary-section-1138-does-not-apply" aMortgage.id = true ∧
    has (securityMortgageRules signedSecurity) "1185-ordinary-section-1139-does-not-apply" aMortgage.id = true ∧
    has (securityMortgageRules signedSecurity) "1185-ordinary-section-1141-does-not-apply" aMortgage.id = true ∧
    has (securityMortgageRules signedSecurity) "1185-ordinary-section-1156-does-not-apply" aMortgage.id = true ∧
    isOpen (securityMortgageRules { signedSecurity with designation := {} }) "1185-security-mortgage-excludes-issue-of-letter" aMortgage.id = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem establishedSecurityRegimeDisablesOtherwiseQualifiedLoanObjection :
    refutes (MortgageDefensesAndRegister.loanObjectionRules loanObjection)
      "1139-owner-application-is-sufficient-registration-basis" aMortgage.id = true ∧
    has (MortgageDefensesAndRegister.loanObjectionRules { loanObjection with
      registerMortgage := { loanObjection.registerMortgage with regime := .ordinary } })
      "1139-owner-application-is-sufficient-registration-basis" aMortgage.id = true := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  { id := "HM-" ++ id, description, findings, asOf := now.tick? }

def package : Package where
  id := "mortgage-replacement-and-security"
  title := "Forderungsauswechslung, Befriedigung, Aufhebung und Sicherungshypothek"
  cases := [
    demo "1180-REPLACEMENT-SAME-CREDITOR"
      "Die bisherige Gläubigerin hält auch die neue Forderung. Eigentümer und Gläubigerin einigen sich über den Wechsel; die konkrete Änderung ist eingetragen."
      (replacementRules sameCreditor),
    demo "1180-REPLACEMENT-WITH-DIFFERENT-CREDITOR"
      "Die Ersatzforderung steht der Kreditbank zu. Die Altbank erklärt die Zustimmung zum genau bezeichneten Wechsel gegenüber dem Grundbuchamt."
      (replacementRules changedCreditor),
    demo "1180-REPLACEMENT-PREVIOUS-CONSENT-MISSING"
      "Die beteiligte Altbank hat der Auswechslung zugunsten der Kreditbank ausdrücklich nicht zugestimmt."
      (replacementRules missingConsent),
    demo "1180-REPLACEMENT-PREVIOUS-CONSENT-OPEN"
      "Für die erforderliche Zustimmung der Altbank ist die Beleglage unvollständig."
      (replacementRules { changedCreditor with consent := {} }),
    demo "1180-REPLACEMENT-PREVIOUS-CONSENT-OTHER-RECIPIENT"
      "Die Erklärung der Altbank ist allein gegenüber einer fremden, aus diesem Vorgang nicht begünstigten Person abgegeben."
      (replacementRules { changedCreditor with consent := saved { priorConsent with recipient := .beneficiary "Fremde Person" } }),
    demo "1180-BILATERAL-AND-CONSENT-BINDING-BEFORE-ENTRY"
      "Die Einigung ist notariell beurkundet und die Altbank hat gegenüber dem zuständigen Grundbuchamt zugestimmt. Die Eintragung steht aus."
      (replacementRules noEntry),
    demo "1180-CONSENT-BINDING-BENEFICIARY-PERMISSION"
      "Die Zustimmungsberechtigte hat dem Begünstigten die rechtlich einschlägige GBO-Bewilligung überlassen. Die Bindungswirkung setzt im belegten späteren Überlassungszeitpunkt ein."
      (replacementRules bindingThroughPermission),
    demo "1180-THIRD-BURDEN-ON-BILATERAL-CHANGE"
      "An der konkret von der Inhaltsänderung betroffenen Hypothek besteht ein Drittpfandrecht. Die erforderliche Drittzustimmung fehlt."
      (replacementRules mainChangeBurden),
    demo "1180-THIRD-BURDEN-ON-PREVIOUS-CREDITOR-CONSENT"
      "Die gesondert bezeichnete Zustimmung der Altbank ist in einem für Dritte rechtlich betroffenen Umfang abgegeben. Die entsprechende Drittzustimmung fehlt."
      (replacementRules prevConsentBurden),
    demo "1180-THIRD-CONSENT-PREVIOUS-CREDITOR-PATH"
      "Dina stimmt dem gesondert bezeichneten Vorgang zur Zustimmung der Altbank gegenüber dem zuständigen Grundbuchamt wirksam zu."
      (replacementRules previousAndThirdConsent),
    demo "1180-RESTRICTION-AFTER-BINDING-AND-APPLICATION"
      "Eine den Erklärenden treffende Verfügungsbeschränkung tritt nach der bereits bindenden Einigung und dem zugeordneten Antrag ein."
      (replacementRules protectedChange),
    demo "1180-RESTRICTION-BEFORE-APPLICATION"
      "Die Verfügungsbeschränkung tritt vor dem zur Inhaltsänderung erforderlichen Antrag ein."
      (replacementRules lateApplication),
    demo "1181-PARTIAL-SATISFACTION-AFTER-REALIZATION"
      "Verwertung am 1. Juni. Aus diesem haftenden Grundstück wird der Gläubiger erst am 20. Juni in Höhe von 4.000 Cent befriedigt."
      (realizedExtinctionRules paid),
    demo "1181-REALIZATION-WITHOUT-SATISFACTION"
      "Eine Verwertung ist beobachtet. Eine Befriedigung des Gläubigers aus ihr ist ausdrücklich nicht eingetreten."
      (realizedExtinctionRules { paid with satisfied := .absent }),
    demo "1181-DIFFERENT-PAYMENT-ORIGIN"
      "Der Zahlungseingang stammt aus einer anderen Leistung. Er ist der bezeichneten Grundstücksverwertung ausdrücklich nicht zugeordnet."
      (realizedExtinctionRules { paid with creditorActuallySatisfiedFromThisObject := .no }),
    demo "1181-QUALIFIED-ACCESSORY-PROCEEDS"
      "Der Befriedigungsbetrag stammt aus einem anderen Gegenstand, dessen Haftung für genau diese Hypothek bei Verwertung positiv belegt ist."
      (realizedExtinctionRules assetProceeds),
    demo "1181-ACCESSORY-COVERAGE-OPEN"
      "Die Erlöszahlung aus einem anderen Gegenstand steht fest. Seine fortbestehende Haftung für diese Hypothek bleibt offen."
      (realizedExtinctionRules { assetProceeds with target := .otherSecuredAsset "Nur bezeichneter Gegenstand" .unknown }),
    demo "1181-JOINT-PARCELS-RELEASED-OUTSIDE-RECOURSE"
      "Aus A werden 4.000 Cent befriedigt. An B geht im Ersatzumfang von 1.800 Cent die Hypothek über. C wird im gesamten Befriedigungsausschnitt frei."
      (realizedExtinctionRules paid ++ jointRealizationRules jointRealization),
    demo "1182-CORRECT-HISTORICAL-OWNER"
      "Rita war die rechtlich einschlägige Eigentümerin von A bei Verwertung. Später wird das Grundstück einer anderen Person zugeordnet."
      (jointRealizationRules { jointRealization with payment := { paid with security := active { aMortgage with owner := "Spätere Eigentümerin" } } }),
    demo "1182-UNRELATED-RECOURSE-RECORD"
      "Der vorhandene Ersatzbefund für B gehört zu einer anderen Verwertung. Der unabhängige Befund für C bleibt verwertbar."
      (jointRealizationRules foreignRecourse),
    demo "1182-BOTH-RESIDUAL-CREDITOR-AND-JUNIOR-RIGHT-PROTECTED"
      "Die Erwerberin macht den rechtlich zugeordneten Regressanteil geltend. Der bei der Bank verbleibende Rest und ein nachrangiges Recht an B sind im konkret nachgewiesenen Umfang nachteilig betroffen."
      (recoursePriorityRules jointRealization priorB pursued),
    demo "1182-FULL-SATISFACTION-WITH-SEPARATE-JUNIOR-RIGHT"
      "Der Gläubiger ist vollständig befriedigt. Die nachrangige Dienstbarkeit an B kann dennoch durch genau diese Geltendmachung beeinträchtigt werden."
      (recoursePriorityRules fullyRealized priorB pursued),
    demo "1182-RANK-EQUAL"
      "Das von der konkreten Geltendmachung nachweislich beeinträchtigte Recht steht mit der übergegangenen Hypothek im gleichen Rang."
      (recoursePriorityRules jointRealization priorB { pursued with third := some { juniorRight with relativeRank := .equal } }),
    demo "1182-RANK-SENIOR"
      "Das andere Recht ist erwiesenermaßen vorrangig. Die zugehörige Anwendung prüft den ausdrücklich gleich- oder nachrangigen Ausschnitt."
      (recoursePriorityRules jointRealization priorB { pursued with third := some { juniorRight with relativeRank := .senior } }),
    demo "1182-HARM-TO-RESIDUAL-CREDITOR-OPEN"
      "Die Restposition besteht nach wie vor, ein Nachteil durch diese Geltendmachung ist für den Restgläubiger offen."
      (recoursePriorityRules jointRealization priorB { pursued with detrimentToResidualCreditor := .unknown }),
    demo "1183-OWNER-CONSENT-AT-CREDITOR"
      "Die Eigentümerin stimmt der konkret bezeichneten rechtsgeschäftlichen Aufhebung gegenüber der berechtigten Gläubigerin wirksam zu. Die Hypothek wird dabei gelöscht."
      (cancellationRules cancellation),
    demo "1183-OWNER-CONSENT-AT-REGISTRY"
      "Die Eigentümerin erklärt ihre Zustimmung zu genau dieser Aufhebung unmittelbar gegenüber dem zuständigen Grundbuchamt."
      (cancellationRules { cancellation with consent := saved { ownerConsent with recipient := .registry reg } }),
    demo "1183-DELETION-ALONE-IS-INSUFFICIENT"
      "Die Aufgabeerklärung und die Löschung sind belegt. Eine Zustimmung der Eigentümerin ist ausdrücklich ausgeschlossen."
      (cancellationRules { cancellation with consent := ⟨none, .yes⟩ }),
    demo "1183-DECLARATION-TO-UNQUALIFIED-RECIPIENT"
      "Die Eigentümerin erklärt sich nur gegenüber einer fremden Person, die im maßgeblichen Zeitpunkt keine Gläubigerin dieser Hypothek ist."
      (cancellationRules { cancellation with consent := saved { ownerConsent with recipient := .creditor "Fremde Person" .no } }),
    demo "1183-CONSENT-WITHOUT-ACTUAL-DELETION"
      "Die wirksame Zustimmung ist nachgewiesen. Eine vollzogene Löschung im Grundbuch steht noch aus."
      (cancellationRules { cancellation with release := { release with deletion := ⟨none, .yes⟩ }, finalEffect := .absent }),
    demo "1183-LATER-CONSENT-WITH-ESTABLISHED-RETROACTIVITY"
      "Das Wirksamwerden der Aufhebung wird aufgrund eines eigenständig belegten rechtlichen Rückbezugs auf den 14. April datiert. Tatsächlicher Zeitpunkt der späteren Zustimmung ist der 12. Mai."
      (cancellationRules subsequentConsent),
    demo "1183-LATER-CONSENT-WITH-OPEN-TEMPORAL-EFFECT"
      "Die Eigentümerin stimmt erst nach dem Löschungszeitpunkt zu. Die rechtliche zeitliche Wirkung dieser nachträglichen Zustimmung bleibt offen."
      (cancellationRules { subsequentConsent with consentEffectTime := .laterConsent .unknown }),
    demo "1184-SECURITY-MORTGAGE-REGISTER-ALONE-INSUFFICIENT"
      "Die belastende Position ist rechtlich als Sicherungshypothek bestellt und eindeutig so im Grundbuch bezeichnet. Der Gläubiger beruft sich zum Forderungsbeweis allein auf den Eintrag."
      (securityMortgageRules signedSecurity ++ securityClaimProofRules signedSecurity registryProof),
    demo "1184-SECURITY-MORTGAGE-INDEPENDENT-CLAIM-PROOF"
      "Die Unterlagen belegen Bestand und Umfang der gesicherten Forderung eigenständig. Die Rechte der Sicherungshypothek sind diesem Betrag zugeordnet."
      (securityMortgageRules signedSecurity ++ securityClaimProofRules signedSecurity evidenceOfClaim),
    demo "1184-SECURITY-DESIGNATION-MISSING"
      "Ein Eintrag mit rechtlicher Bezeichnung als Sicherungshypothek ist ausdrücklich nicht vorhanden."
      (securityMortgageRules { signedSecurity with designation := ⟨none, .yes⟩ }),
    demo "1184-SECURITY-DESIGNATION-OPEN"
      "Der belastende Inhalt ist noch nicht ausreichend im Register abgelesen. Die Artbezeichnung für genau diese Hypothek bleibt offen."
      (securityMortgageRules { signedSecurity with designation := {} }),
    demo "1185-SECURITY-MORTGAGE-EXCLUDES-LETTER-AND-FOUR-SECTIONS"
      "Die bestellte Sicherungshypothek ist im Grundbuch eindeutig bezeichnet. Die Erteilung des Hypothekenbriefs und die vier genannten ordentlichen Vorschriften werden getrennt ausgewertet."
      (securityMortgageRules signedSecurity ++ MortgageDefensesAndRegister.loanObjectionRules loanObjection)
  ]

end GermanLegalLean.BGB.MortgageReplacementAndSecurity
