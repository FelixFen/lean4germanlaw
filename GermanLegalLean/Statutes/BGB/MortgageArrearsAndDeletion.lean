import GermanLegalLean.Statutes.BGB.MortgageOwnerAndDebtorProtection
import GermanLegalLean.Statutes.BGB.PriorityNotice
import GermanLegalLean.Statutes.BGB.LandRegisterRank

namespace GermanLegalLean.BGB.MortgageArrearsAndDeletion

open AvoidanceGrounds (Moment Observation)
open MortgageEstablishmentAndScope (Money MortgageRef)

abbrev arrearsEndsSource := "bgb.1178.1.1.arrears-mortgage-extinguishes-on-union"
abbrev arrearsThirdPartySource := "bgb.1178.1.2.third-right-prevents-extinction-while-existing"
abbrev arrearsWaiverSource := "bgb.1178.2.1.waiver-by-declaration-toward-owner"
abbrev arrearsConsentSource := "bgb.1178.2.2.consent-by-holder-of-right-in-arrears-claim"
abbrev arrearsConsentReceiverSource := "bgb.1178.2.3.consent-toward-beneficiary"
abbrev arrearsIrrevocableSource := "bgb.1178.2.3.irrevocable-effective-consent"
abbrev contractedDeletionSource := "bgb.1179.1.contractual-deletion-security-on-union"
abbrev otherRightSource := "bgb.1179.1.1.other-equal-or-lower-right"
abbrev rightClaimSource := "bgb.1179.1.2.claim-to-other-right-or-to-property"
abbrev futureRightClaimSource := "bgb.1179.1.2.future-or-conditional-claim-suffices"
abbrev competingDeletionSource := "bgb.1179a.1.1.creditors-statutory-deletion-claim"
abbrev particularSuccessionSource := "bgb.1179a.1.2.each-owner-liable-for-union-in-ownership"
abbrev equivalentNoticeSource := "bgb.1179a.1.3.claim-protected-as-by-simultaneous-notice"
abbrev neverArisingClaimSource := "bgb.1179a.2.1.never-arising-claim-delays-deletion-including-past-unions"
abbrev beforeDeliveryNoClaimSource := "bgb.1179a.2.2.prior-letter-delivery-not-a-deletion-ground"
abbrev registeredBeneficiarySource := "bgb.1179a.3.1.registered-creditor-in-1163-case"
abbrev retreatingEntrySource := "bgb.1179a.4.1.rank-change-entry-replaces-original-registration"
abbrev deletionExclusionOptionSource := "bgb.1179a.5.1.deletion-exclusion-as-mortgage-content"
abbrev deletionPartialExclusionSource := "bgb.1179a.5.1.limited-exclusion-by-union-type"
abbrev deletionExcludedRegisterSource := "bgb.1179a.5.2.exclusion-identifies-affected-mortgages"
abbrev deletionExclusionReferenceSource := "bgb.1179a.5.2.limited-exclusion-may-reference-entry-authorisation"
abbrev historicalExclusionSource := "bgb.1179a.5.3.lifting-exclusion-does-not-revive-closed-union"
abbrev ownMortgageSource := "bgb.1179b.1.1.registered-or-letter-qualified-creditor"
abbrev ownMortgageReferencesSource := "bgb.1179b.2.1.corresponding-application-of-listed-1179a-branches"

private def premise (label : String) (value : Evidence) (refs : List String) : Guard := .fact label value refs
private def gap (label : String) (refs : List String) : Guard := premise label .unknown refs
private def complete (label : String) (value : Evidence) (refs : List String) : Guard :=
  premise label (if value == .no then .unknown else value) refs
private def atTick (o : Observation) : Option Tick := o.when?.bind Moment.tick?
private def same (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a
private def strictlyBefore (a b : Moment) : Bool := a.noLaterThan b && !b.noLaterThan a
private def laterOf (a b : Moment) : Moment := if a.noLaterThan b then b else a

private def timing (a b : Observation) (accept : Moment → Moment → Bool) (label : String) (refs : List String) : Guard :=
  match a, b with
  | .occurred x, .occurred y => .check label (accept x y)
  | .disputed, _ | _, .disputed => premise label .disputed refs
  | .absent, _ | _, .absent => premise label .no refs
  | _, _ => gap label refs

private def timeTest (a : Observation) (label : String) (refs : List String) (check : Moment → Guard) : Guard :=
  match a with
  | .occurred x => check x
  | .disputed => premise label .disputed refs
  | .absent => premise label .no refs
  | .unknown => gap label refs

private def branch (id : String) (refs : List String) (subject outcome : String) (condition : Guard)
    (time : Observation := .unknown) : Branch String :=
  ⟨id, refs.eraseDups, subject, outcome, condition, if condition.established then atTick time else none⟩

inductive ArrearsKind where
  | interestArrears (actuallyInArrears : Evidence)
  | otherAncillaryArrears (actuallyInArrears : Evidence)
  | reimbursableCosts (expensePayableToCreditor : Evidence)
  | notCovered | unknown | disputed
  deriving Repr

structure ArrearsSecurity where
  mortgage : MortgageRef
  id : String
  ancillaryClaim : String
  slice : Money
  kind : ArrearsKind := .unknown
  qualifyingSecurityForThisIndividualClaim : Evidence := .unknown
  deriving Repr

def ArrearsSecurity.guard (f : ArrearsSecurity) (refs : List String) : Guard := .all [f.mortgage.guard,
  .check "Hypothekenanteil ist der konkret bezeichneten Einzelforderung und dem bezifferten Ausschnitt zugeordnet"
    (!f.id.isEmpty && !f.ancillaryClaim.isEmpty && f.ancillaryClaim != f.mortgage.securedClaim && f.slice.positive),
  premise "Dingliche Haftung bestand unmittelbar vor diesem Vorgang im Betrag für dieselbe Einzelleistung"
    f.qualifyingSecurityForThisIndividualClaim refs,
  match f.kind with
  | .interestArrears e => premise "Die konkret bezeichneten Zinsen waren rückständig" e refs
  | .otherAncillaryArrears e => premise "Es handelt sich um eine rückständige andere Nebenleistung" e refs
  | .reimbursableCosts e => premise "Der Anspruch betrifft dem Gläubiger zu erstattende Kosten" e refs
  | .notCovered => .bottom
  | .unknown => gap "Einordnung als Zinsrückstand, sonstiger Nebenleistungsrückstand oder geschuldete Kosten" refs
  | .disputed => premise "Art des Anspruchs aus der einzelnen Leistung ist streitig" .disputed refs]

structure ArrearsThirdRight where
  right : String
  holder : String
  mortgage : String
  arrears : String
  claim : String
  inExistenceForThisSlice : Evidence := .unknown
  deriving Repr

structure ThirdRightSnapshot where
  mortgage : String
  claim : String
  atTime : Observation := .unknown
  examined : List ArrearsThirdRight := []
  reviewedAllRelevant : Evidence := .unknown
  deriving Repr

private def ArrearsThirdRight.scope (r : ArrearsThirdRight) (f : ArrearsSecurity) (participant : String) : Bool :=
  !r.right.isEmpty && !r.holder.isEmpty && r.holder != participant && r.mortgage == f.mortgage.id &&
    r.arrears == f.id && r.claim == f.ancillaryClaim

private def ThirdRightSnapshot.scope (s : ThirdRightSnapshot) (f : ArrearsSecurity) (event : Observation) (refs : List String) : Guard :=
  .all [.check "Erhebung bezieht sich auf genau die Hypothek und den einzelnen Leistungsanspruch"
      (s.mortgage == f.mortgage.id && s.claim == f.ancillaryClaim),
    timing s.atTime event same "Drittrechte werden für dieselbe zeitliche Anspruchslage beurteilt" refs]

private def ThirdRightSnapshot.selected (s : ThirdRightSnapshot) (f : ArrearsSecurity) (participant : String) : List ArrearsThirdRight :=
  s.examined.filter (·.scope f participant)

private def ThirdRightSnapshot.indication (s : ThirdRightSnapshot) (f : ArrearsSecurity)
    (participant : String) (refs : List String) : Guard :=
  let selected := s.selected f participant
  let candidates := selected.map fun h =>
    if (selected.filter (·.right == h.right)).length == 1 then
      premise s!"Drittrecht {h.right} besteht am konkret betroffenen Anspruchsausschnitt" h.inExistenceForThisSlice refs
    else premise s!"Mehrere Belege für dasselbe Drittrecht {h.right}" .disputed refs
  let absence := if s.examined.length == selected.length then s.reviewedAllRelevant else .unknown
  .any (candidates ++ [.deny (complete "Alle möglicherweise einschlägigen Drittrechte sind erfasst" absence refs)])

structure ArrearsUnion where
  security : ArrearsSecurity
  person : String
  joinedAt : Observation := .unknown
  actualMortgageAndLandOwnerAtUnion : Evidence := .unknown
  positionsJoinedAtThisEvent : Evidence := .unknown
  thirdRightsAtUnion : ThirdRightSnapshot
  deriving Repr

def ArrearsUnion.guard (f : ArrearsUnion) (refs : List String) : Guard := .all [f.security.guard refs,
  .check "Die Positionen sind derselben konkreten Eigentümerperson zugeordnet" !f.person.isEmpty,
  f.joinedAt.seen f.security.mortgage.asOf "Eigentum und Hypothekenausschnitt vereinigen sich beim festgestellten Ereignis" refs,
  premise "Die bezeichnete Person hält beim Vorgang Grundstückseigentum und die Hypothek für den Leistungsanspruch"
    f.actualMortgageAndLandOwnerAtUnion refs,
  premise "Die beiden Rechtspositionen vereinigen sich hier tatsächlich" f.positionsJoinedAtThisEvent refs]

def arrearsUnionRules (f : ArrearsUnion) : List (Branch String) :=
  let a := f.security
  let refs := [arrearsEndsSource, arrearsThirdPartySource]
  let basis := Guard.all [f.guard refs, f.thirdRightsAtUnion.scope a f.joinedAt refs]
  let blocking := f.thirdRightsAtUnion.indication a f.person refs
  [branch "1178-arrears-security-expires-at-union" refs a.id
    "Die Hypothek für den genau bezeichneten Anspruch erlischt mit ihrer Vereinigung mit dem Eigentum."
    (.all [basis, .deny blocking]) f.joinedAt,
   branch "1178-existing-third-right-prevents-extinction-at-union" [arrearsThirdPartySource] a.id
    "Das Drittrecht am Leistungsanspruch verhindert das Erlöschen der für ihn bestehenden Hypothek in diesem Zeitpunkt."
    (.all [basis, blocking]) f.joinedAt]

structure SubsequentClearance where
  firstWithoutProtection : Observation := .unknown
  laterThirdRights : ThirdRightSnapshot
  sameUnionContinuesAtClearance : Evidence := .unknown
  firstLossOfAllRelevantProtection : Evidence := .unknown
  deriving Repr

def arrearsExtinctionAfterThirdRightsRule (f : ArrearsUnion) (later : SubsequentClearance) : Branch String :=
  let a := f.security
  let refs := [arrearsEndsSource, arrearsThirdPartySource]
  branch "1178-arrears-security-expires-when-last-relevant-third-right-ends-during-union" refs a.id
    "Mit Wegfall des bis dahin wirksamen Drittrechtsschutzes erlischt die Hypothek für denselben Anspruch während der fortbestehenden Vereinigung."
    (.all [f.guard refs, f.thirdRightsAtUnion.scope a f.joinedAt refs, f.thirdRightsAtUnion.indication a f.person refs,
      later.firstWithoutProtection.seen a.mortgage.asOf "Späterer Wegfall des Drittrechtsschutzes ist belegt" refs,
      timing f.joinedAt later.firstWithoutProtection strictlyBefore "Ende des Schutzes liegt nach der Vereinigung" refs,
      later.laterThirdRights.scope a later.firstWithoutProtection refs,
      .deny (later.laterThirdRights.indication a f.person refs),
      premise "Dieselbe Vereinigung setzt sich bis zu diesem Zeitpunkt unverändert fort" later.sameUnionContinuesAtClearance refs,
      premise "Zu diesem Zeitpunkt fällt nach dem beurteilten Verlauf erstmals der letzte rechtlich einschlägige Schutz weg"
        later.firstLossOfAllRelevantProtection refs]) later.firstWithoutProtection

structure ArrearsConsent where
  waiver : String
  right : String
  claim : String
  byHolder : String
  toward : String
  received : Observation := .unknown
  consentLegallyEffectiveForThisWaiver : Evidence := .unknown
  deriving Repr

structure ArrearsWaiver where
  id : String
  security : ArrearsSecurity
  creditor : String
  declaringTime : Observation := .unknown
  ownerReceived : String
  benefitingPerson : String
  legalEffectAt : Observation := .unknown
  thirdRightsCutoff : Observation := .unknown
  applicableCutoffLegallyDetermined : Evidence := .unknown
  bothPartyRolesAtDeclaration : Evidence := .unknown
  actuallyDeclaredToOwner : Evidence := .unknown
  benefitRecipientLegallyDesignated : Evidence := .unknown
  otherwiseIndependentlyEffective : Evidence := .unknown
  thirdRights : ThirdRightSnapshot
  consents : List ArrearsConsent := []
  allConsentsReviewed : Evidence := .unknown
  deriving Repr

private def ArrearsWaiver.declaration (f : ArrearsWaiver) (refs : List String) : Guard :=
  .all [f.security.guard refs,
    .check "Verzichtsvorgang, Gläubiger, Erklärungsempfänger und Begünstigter sind konkret bezeichnet"
      (!f.id.isEmpty && !f.creditor.isEmpty && !f.ownerReceived.isEmpty && !f.benefitingPerson.isEmpty),
    f.declaringTime.seen f.security.mortgage.asOf "Verzichtserklärung ist dem Eigentümer gegenüber abgegeben" refs,
    premise "Erklärende Person ist beim Verzicht Gläubiger des Hypothekenausschnitts und Empfänger ist Eigentümer"
      f.bothPartyRolesAtDeclaration refs,
    premise "Verzicht gegenüber dieser Person betrifft rechtswirksam genau diesen Leistungsanspruch"
      f.actuallyDeclaredToOwner refs]

private def ArrearsWaiver.consentFor (f : ArrearsWaiver) (r : ArrearsThirdRight) (c : ArrearsConsent) (refs : List String) : Guard :=
  .all [.check "Zustimmung betrifft diesen Verzicht und dasselbe Recht am Leistungsausschnitt"
      (c.waiver == f.id && c.right == r.right && c.claim == f.security.ancillaryClaim && c.byHolder == r.holder),
    .check "Zustimmung ist gerade dem rechtlich Begünstigten gegenüber erklärt" (c.toward == f.benefitingPerson),
    premise "Diese Empfangsperson ist im angesprochenen Umfang rechtlich Begünstigte des Verzichts"
      f.benefitRecipientLegallyDesignated refs,
    c.received.seen f.security.mortgage.asOf "Zustimmung ist beim Begünstigten rechtlich beobachtet" refs,
    premise "Zustimmender ist zum Vorgang berechtigt und die Zustimmung bezieht sich rechtlich auf genau diesen Verzicht"
      c.consentLegallyEffectiveForThisWaiver refs]

private def ArrearsWaiver.consentGuard (f : ArrearsWaiver) (r : ArrearsThirdRight) (refs : List String) : Guard :=
  match f.consents.filter (fun c => c.waiver == f.id && c.right == r.right && c.claim == f.security.ancillaryClaim) with
  | [c] => f.consentFor r c refs
  | [] => .deny (complete "Wirksame Zustimmungen zu diesem Verzicht sind vollständig erhoben" f.allConsentsReviewed refs)
  | _ => premise "Zu demselben Drittrecht stehen mehrere Zustimmungsbelege zur Prüfung" .disputed refs

def arrearsWaiverRules (f : ArrearsWaiver) : List (Branch String) :=
  let refs := [arrearsWaiverSource, arrearsConsentSource, arrearsConsentReceiverSource, arrearsIrrevocableSource]
  let a := f.security
  let entries := f.thirdRights.selected a f.creditor
  let scope := Guard.all [f.declaration refs, f.thirdRights.scope a f.thirdRightsCutoff refs,
    f.thirdRightsCutoff.seen a.mortgage.asOf "Maßgeblicher Zeitpunkt für die Drittzustimmung liegt fest" refs,
    premise "Der Prüfzeitpunkt für die bei diesem Verzicht bestehenden Drittrechte ist rechtlich bestimmt"
      f.applicableCutoffLegallyDetermined refs]
  let completeCoverage := complete "Für diese Leistung sind sämtliche bei dem Verzicht relevanten Drittrechte geprüft"
    (if entries.length == f.thirdRights.examined.length then f.thirdRights.reviewedAllRelevant else .unknown) refs
  let permissions := entries.map fun r =>
    let rightFound := premise "Drittrecht besteht im maßgeblichen Zeitpunkt für diesen Anspruchsausschnitt" r.inExistenceForThisSlice refs
    if (entries.filter (·.right == r.right)).length == 1 then .any [.deny rightFound, f.consentGuard r refs]
    else premise "Zustimmungserfordernis ist wegen konkurrierender Drittrechtseinträge streitig" .disputed refs
  let consentEffectiveness := Guard.all (completeCoverage :: permissions)
  let concluded := Guard.all [scope, consentEffectiveness,
    f.legalEffectAt.seen a.mortgage.asOf "Zeitpunkt, in dem der Verzicht rechtlich wirkt, ist bestimmt" refs,
    timing f.declaringTime f.legalEffectAt Moment.noLaterThan "Wirkungsbeginn liegt frühestens bei der Erklärung des Verzichts" refs,
    premise "Alle Wirksamkeitsvoraussetzungen für den Verzicht auf diese einzelne Haftung sind zum ausgewiesenen Wirkungsbeginn geprüft"
      f.otherwiseIndependentlyEffective refs]
  let consentBranches := entries.flatMap fun r =>
    let rightFound := premise "Das genau zugeordnete Recht am Leistungsanspruch besteht" r.inExistenceForThisSlice refs
    let required := Guard.all [scope, rightFound]
    let recorded := f.consents.find? (fun v => v.waiver == f.id && v.right == r.right && v.claim == a.ancillaryClaim)
    let consentTime := recorded.map (·.received) |>.getD .unknown
    let effective := Guard.all [required, f.consentGuard r refs]
    [branch "1178-waiver-requires-consent-of-this-third-rights-holder" [arrearsConsentSource] r.right
      "Für den Verzicht auf die Haftung für diesen Anspruch ist die Zustimmung des konkret bezeichneten Drittberechtigten erforderlich."
      required f.thirdRightsCutoff,
     branch "1178-effective-consent-declared-to-recipient" [arrearsConsentReceiverSource] r.right
      "Die erforderliche Zustimmung für die Einzelleistung ist dem Begünstigten gegenüber wirksam erklärt."
      effective consentTime,
     branch "1178-effective-third-consent-is-irrevocable" [arrearsIrrevocableSource] r.right
      "Die konkret wirksam erteilte Drittzustimmung zum Verzicht ist unwiderruflich."
      effective consentTime]
  branch "1178-waiver-of-arrears-security-effective-with-owner-declaration" [arrearsWaiverSource, arrearsConsentSource] a.id
    "Der Verzicht auf die bezeichnete Hypothek für die Einzelleistung ist aufgrund der Erklärung gegenüber dem Eigentümer wirksam."
    concluded f.legalEffectAt :: consentBranches

inductive OtherRightClass where
  | otherLandRight | mortgage | landCharge | annuityCharge | unrelated | unknown | disputed
  deriving Repr

inductive RightRank where
  | senior | equal | junior | unknown | disputed
  deriving Repr

structure QualifyingLandRight where
  id : String
  plot : String
  lawfullyBelongsToOrIsOwedTo : String
  kind : OtherRightClass := .unknown
  rankRelativeToMortgage : RightRank := .unknown
  preciseRightAndRankLegallyDetermined : Evidence := .unknown
  deriving Repr

private def QualifyingLandRight.guard (r : QualifyingLandRight) (m : MortgageRef) (beneficiary : String)
    (refs : List String) : Guard := .all [
  .check "Eigenständig bezeichnetes Recht bezieht sich auf dasselbe Grundstück und genau den Vormerkungsbegünstigten"
    (!r.id.isEmpty && r.id != m.id && r.plot == m.land.id && r.lawfullyBelongsToOrIsOwedTo == beneficiary),
  match r.kind with
  | .otherLandRight => .top
  | .mortgage | .landCharge | .annuityCharge | .unrelated => .bottom
  | .unknown => gap "Einordnung als anderes Recht am Grundstück" refs
  | .disputed => premise "Art des bezeichneten Rechts ist streitig" .disputed refs,
  match r.rankRelativeToMortgage with
  | .equal | .junior => .top
  | .senior => .bottom
  | .unknown => gap "Rechtlich einschlägiger Rang des anderen Rechts" refs
  | .disputed => premise "Rang des anderen Rechts ist streitig" .disputed refs,
  premise "Recht, Partei und Verhältnis zum Rang der konkreten Hypothek sind für die Sicherung rechtlich bestimmt"
    r.preciseRightAndRankLegallyDetermined refs]

inductive EntitlementObject where
  | grantOfQualifyingRight (right : QualifyingLandRight)
  | acquisitionOfParcel (parcel : String) (legallyOwnsOrWouldOwnThisClaim : Evidence)
  | other | unknown | disputed
  deriving Repr

structure PurchaserEntitlement where
  id : String
  rightHolder : String
  object : EntitlementObject := .unknown
  stage : PriorityNotice.ClaimStage := .unknown
  legallyExistsInThisForm : Evidence := .unknown
  deriving Repr

inductive InterestForDeletionNotice where
  | existingOtherRight (right : QualifyingLandRight) (actuallyHeld : Evidence)
  | rightOrOwnershipClaim (claim : PurchaserEntitlement)
  | outsideScope | unknown | disputed
  deriving Repr

structure ContractualDeletionCase where
  mortgage : MortgageRef
  undertaking : PriorityNotice.Claim
  promised : Observation := .unknown
  wasOwnerAtPromise : Evidence := .unknown
  validPromiseToDeleteForUnion : Evidence := .unknown
  interestAtProposedEntry : InterestForDeletionNotice := .unknown
  deriving Repr

def ContractualDeletionCase.scope (f : ContractualDeletionCase) : Guard :=
  let m := f.mortgage
  let c := f.undertaking
  let refs := [contractedDeletionSource]
  .all [m.guard, c.suitable,
    .check "Das Versprechen des bezeichneten Eigentümers gilt gegenüber einer anderen Person und erfasst die Löschung der zugeordneten Hypothek"
      (c.target == .landRight m.land.id m.id && c.requestedRight == m.id && c.direction == .extinguish &&
        c.debtor != c.originalCreditor),
    f.promised.seen m.asOf "Das grundstücksbezogene Löschungsversprechen ist erklärt" refs,
    premise "Der rechtlich gebundene Versprechende ist beim Vorgang Eigentümer dieses Grundstücks" f.wasOwnerAtPromise refs,
    premise "Die vertragliche Verpflichtung betrifft genau die Löschung bei Vereinigung dieser Hypothek mit dem Eigentum"
      f.validPromiseToDeleteForUnion refs]

private def ContractualDeletionCase.beneficiaryGuard (f : ContractualDeletionCase) (existing futureOnly : Bool) : Guard :=
  let p := f.undertaking.originalCreditor
  match f.interestAtProposedEntry with
  | .existingOtherRight r held => if !existing then .bottom else
    .all [r.guard f.mortgage p [otherRightSource], premise "Das zulässige andere Recht steht dem Begünstigten am bezeichneten Grundstück zu"
      held [otherRightSource]]
  | .rightOrOwnershipClaim c => if existing then .bottom else
    let refs := if futureOnly then [rightClaimSource, futureRightClaimSource] else [rightClaimSource]
    .all [.check "Der Anspruch steht gerade der durch die Löschungsvormerkung gesicherten Person zu"
        (!c.id.isEmpty && c.rightHolder == p),
      premise "Der andere Rechtsanspruch ist rechtlich im bezeichneten Stadium begründet" c.legallyExistsInThisForm refs,
      premise "Für die Sicherung genügt ein bestehender, künftiger oder bedingter Anspruch"
        (if futureOnly then c.stage.prospective else c.stage.supported) refs,
      match c.object with
      | .grantOfQualifyingRight r => r.guard f.mortgage p refs
      | .acquisitionOfParcel parcel belongs => .all [
          .check "Übereignungsanspruch betrifft genau dieses Grundstück" (parcel == f.mortgage.land.id),
          premise "Diese Person ist die rechtlich Begünstigte der zugesagten Grundstücksübertragung" belongs refs]
      | .other => .bottom
      | .unknown => gap "Der Anspruch betrifft die Übertragung des Grundstücks oder Einräumung eines geeigneten anderen Rechts" refs
      | .disputed => premise "Gegenstand des anderen Rechtsanspruchs ist streitig" .disputed refs]
  | .outsideScope => .bottom
  | .unknown => gap "Sicherungsinteresse aus anderem dinglichen Recht oder aus Anspruch auf Recht oder Eigentum" [contractedDeletionSource]
  | .disputed => premise "Das für die Vormerkung erforderliche Sicherungsinteresse ist streitig" .disputed [contractedDeletionSource]

def contractualDeletionRules (f : ContractualDeletionCase) : List (Branch String) :=
  let refs := [contractedDeletionSource]
  let c := f.undertaking
  let supported := f.scope
  [branch "1179-deletion-promise-may-be-secured-by-notice" refs c.id
      "Die vertragliche Löschungspflicht für den Vereinigungsfall kann nach § 1179 durch eine Vormerkung gesichert werden."
      (.all [supported, .any [f.beneficiaryGuard true false, f.beneficiaryGuard false false]]) f.promised,
   branch "1179-standing-because-different-equal-or-junior-right" [otherRightSource] c.id
      "Der Begünstigte hat am selben Grundstück ein rechtlich erfasstes anderes gleich- oder nachrangiges Recht."
      (.all [supported, f.beneficiaryGuard true false]) f.promised,
   branch "1179-standing-because-right-or-ownership-is-owed" [rightClaimSource] c.id
      "Der Begünstigte hat den geeigneten Anspruch auf Einräumung eines anderen Rechts oder Übertragung des Eigentums."
      (.all [supported, f.beneficiaryGuard false false]) f.promised,
   branch "1179-future-or-conditional-entitlement-qualifies" [futureRightClaimSource] c.id
      "Das Sicherungsinteresse wird durch den rechtlich bezeichneten künftigen oder bedingten Anspruch gestützt."
      (.all [supported, f.beneficiaryGuard false true]) f.promised]

def contractualNoticeEntryRule (f : ContractualDeletionCase) (n : PriorityNotice.Notice) (entry : Observation) : Branch String :=
  let c := f.undertaking
  let refs := [contractedDeletionSource, PriorityNotice.claimSource, PriorityNotice.orderSource, PriorityNotice.authorizationSource]
  branch "1179-the-specifically-qualified-notice-is-actually-entered" refs c.id
    "Die Vormerkung, welche den vertraglichen Anspruch auf Löschung dieser Hypothek sichert, ist für denselben Anspruch eingetragen."
    (.all [f.scope, .any [f.beneficiaryGuard true false, f.beneficiaryGuard false false],
      .check "Vormerkung betrifft den rechtlich qualifizierten Löschungsanspruch und seine Parteien"
        (n.claim.id == c.id && n.claim.target == c.target && n.claim.requestedRight == c.requestedRight &&
          n.claim.originalCreditor == c.originalCreditor && n.claim.debtor == c.debtor && n.claim.direction == c.direction),
      entry.seen f.mortgage.asOf "Zuordnung der tatsächlichen Eintragung zum geprüften Zeitpunkt" refs,
      timing f.promised entry Moment.noLaterThan "Löschungsversprechen geht der beanspruchten Sicherung voraus" refs,
      match atTick entry with
      | some atTime => .all [n.registeredAt atTime, .check "Eintragungsbeleg weist denselben rechtlichen Zeitpunkt aus"
          (n.entryTime == some atTime)]
      | none => gap "Zeitmarke des tatsächlichen Registervollzugs" refs]) entry

inductive EndHistory where
  | continuedThrough (through : Moment) (continuationLegallyVerified : Evidence)
  | ended (atTime : Observation) (endingLegallyVerified : Evidence)
  | unknown | disputed
  deriving Repr

private def EndHistory.contains (endHistory : EndHistory) (start : Observation) (time : Moment)
    (label : String) (refs : List String) : Guard :=
  match endHistory with
  | .continuedThrough through verified => .all [
      if time.noLaterThan through then .top else gap (label ++ ": Erhebung reicht nicht bis dahin") refs,
      timing start (.occurred through) Moment.noLaterThan (label ++ ": Erhebung umfasst den Beginn") refs,
      complete label verified refs]
  | .ended stop verified => .all [
      timing start stop strictlyBefore (label ++ ": Ende liegt nach dem wirksamen Beginn") refs,
      timing (.occurred time) stop strictlyBefore label refs,
      premise "Bezeichnetes Ende betrifft diese Rechtsposition" verified refs]
  | .unknown => gap label refs
  | .disputed => premise label .disputed refs

inductive UnionOrigin where
  | ordinary (properlyEstablished : Evidence)
  | notYetArisenUnder1163 (willNeverAriseWasEstablished : Observation) (definitiveNonoccurrence : Evidence)
  | temporarilyWithOwnerBeforeLetterHandover (qualifiesUnder1163SecondParagraph : Evidence)
  | outsideScope | unknown | disputed
  deriving Repr

structure DeletionUnion where
  id : String
  mortgage : String
  parcel : String
  ownerAndMortgageHolder : String
  joined : Observation := .unknown
  history : EndHistory := .unknown
  origin : UnionOrigin := .unknown
  identicalPositionsUnitedThen : Evidence := .unknown
  deriving Repr

private def DeletionUnion.scope (u : DeletionUnion) (m : MortgageRef) (refs : List String) : Guard :=
  .all [.check "Vereinigung betrifft dieselbe Hypothek am Grundstück und dieselbe konkret bezeichnete Person"
      (!u.id.isEmpty && !u.ownerAndMortgageHolder.isEmpty && u.mortgage == m.id && u.parcel == m.land.id),
    u.joined.seen m.asOf "Hypothek und Grundstückseigentum haben sich tatsächlich vereinigt" refs,
    premise "Gerade diese Hypothek und dasselbe Grundstückseigentum sind in der bezeichneten Person vereinigt"
      u.identicalPositionsUnitedThen refs]

private def DeletionUnion.contains (u : DeletionUnion) (time : Moment) (refs : List String) : Guard :=
  .all [timing u.joined (.occurred time) Moment.noLaterThan "Die Vereinigung hatte zur geprüften Zeit bereits begonnen" refs,
    match u.joined, u.history with
    | .occurred start, .unknown => if same start time then .top
      else gap "Relevante Vereinigung besteht im weiteren geprüften Zeitpunkt" refs
    | _, history => history.contains u.joined time "Relevante Vereinigung besteht im geprüften Zeitpunkt" refs]

inductive OwnershipAcquisition where
  | atOriginalOrAdjustedAnchor (heldAtAnchor : Evidence)
  | byParticularSuccession (former : String) (legallyParticularSuccession : Evidence)
  | otherSuccession | unknown | disputed
  deriving Repr

structure DeletionOwnerPeriod where
  parcel : String
  party : String
  started : Observation := .unknown
  ownership : OwnershipAcquisition := .unknown
  history : EndHistory := .unknown
  exactPropertyPeriodLegallyDetermined : Evidence := .unknown
  deriving Repr

private def DeletionOwnerPeriod.anchorGuard (d : DeletionOwnerPeriod) (anchor : Observation) (refs : List String) : Guard :=
  match d.ownership with
  | .atOriginalOrAdjustedAnchor held => .all [
      timing d.started anchor Moment.noLaterThan "Eigentum bestand ab dem maßgeblichen Eintragungsanker" refs,
      premise "Bezeichnete Person war im maßgeblichen Eintragungszeitpunkt Eigentümer" held refs]
  | .byParticularSuccession former legally => .all [
      .check "Rechtsvorgänger in der Sondernachfolge ist konkret und verschieden" (!former.isEmpty && former != d.party),
      timing anchor d.started strictlyBefore "Sondernachfolge erfolgt nach dem Eintragungsanker" refs,
      premise "Rechtlich einschlägiger Eigentumsübergang durch Sondernachfolge ist festgestellt" legally refs]
  | .otherSuccession => gap "Andere Eigentumsnachfolge bedarf eigener rechtlicher Beurteilung" refs
  | .unknown => gap "Eigentum am Eintragungsanker oder spätere Sondernachfolge" refs
  | .disputed => premise "Grundlage der Eigentümerstellung im Bezugszeitraum ist streitig" .disputed refs

private def DeletionOwnerPeriod.within (d : DeletionOwnerPeriod) (u : DeletionUnion) (target : MortgageRef)
    (anchor : Observation) (time : Moment) (refs : List String) : Guard :=
  .all [.check "In Anspruch genommene Person war für das vereinigte Recht und Grundstück im passenden Eigentümerzeitraum bezeichnet"
      (d.parcel == target.land.id && d.party == u.ownerAndMortgageHolder),
    d.started.seen target.asOf "Beginn der nachgewiesenen Eigentümerphase ist belegt" refs,
    premise "Die Eigentümerphase gehört rechtlich genau zu demselben Grundstück" d.exactPropertyPeriodLegallyDetermined refs,
    d.anchorGuard anchor refs,
    d.history.contains d.started time "Bezeichnete Person war zu diesem Zeitpunkt Eigentümer dieses Grundstücks" refs]

inductive RegistrationAnchor where
  | originalEntry (regTime : Observation) (forThisBenefitingMortgage : Evidence)
  | newRankEntry (change : LandRegisterRank.RankChange) (regTime : Observation)
      (effectiveRankChangeAndTargetConnection : Evidence)
  | unknown | disputed
  deriving Repr

private def RegistrationAnchor.time : RegistrationAnchor → Observation
  | .originalEntry atTime _ | .newRankEntry _ atTime _ => atTime
  | .unknown => .unknown | .disputed => .disputed

structure RegisteredClaimant where
  book : LandRegisterPresumptions.BookSnapshot
  claimant : String
  registeredParty : String
  directOrLegalSuccessor : Evidence := .unknown
  deriving Repr

inductive DeletionClaimant where
  | actualCreditor (person : String) (holdsBenefitingMortgage : Evidence)
  | registerBased1163 (r : RegisteredClaimant) (benefiting1163Condition : Evidence) (notEnteredForOwnerOrSuccessor : Evidence)
  | ownMortgageRegistered (r : RegisteredClaimant)
  | ownMortgageLetter (chain : MortgageTransferAndLetterReliance.CertificateChain)
  | others | unknown | disputed
  deriving Repr

private def DeletionClaimant.name : DeletionClaimant → String
  | .actualCreditor p _ => p
  | .registerBased1163 r .. | .ownMortgageRegistered r => r.claimant
  | .ownMortgageLetter c => c.holder
  | _ => ""

private def RegisteredClaimant.scope (r : RegisteredClaimant) (m : MortgageRef) (allowSuccessor : Bool)
    (refs : List String) : Guard :=
  .all [.check "Registerstand betrifft exakt die geprüfte Hypothekenposition und die bezeichnete Gläubigerperson"
      (r.book.subject == .landRight m.land.id m.id && !r.registeredParty.isEmpty && !r.claimant.isEmpty),
    match m.asOf.tick? with
    | some t => r.book.guard t (refs.headD competingDeletionSource)
    | none => gap "Zeitmarke des für die Legitimation maßgeblichen Registerstandes" refs,
    match r.book.state with
    | .entered p _ => .check "Festgestellte Eintragung weist diesen konkreten Gläubiger aus" (p == r.registeredParty)
    | .unknown => gap "Buchstand der eingetragenen Person" refs
    | .disputed => premise "Registerstand der eingetragenen Person ist streitig" .disputed refs
    | _ => .bottom,
    if allowSuccessor then premise "Auftretende Person ist der eingetragene Gläubiger oder sein Rechtsnachfolger"
      r.directOrLegalSuccessor refs
    else .check "Person ist selbst als Gläubiger eingetragen" (r.claimant == r.registeredParty)]

inductive ExclusionCoverage where
  | allUnions
  | limited (coveredInThisEpisode : Evidence) (authorisationReference : Option String := none)
  | unknown | disputed
  deriving Repr

inductive ExclusionEnd where
  | stillEffective (confirmed : Evidence)
  | lifted (liftedAt : Observation) (legallyLifted : Evidence)
  | unknown | disputed
  deriving Repr

structure DeletionExclusion where
  id : String
  beneficiaryMortgage : String
  parcel : String
  registersAgainst : List String
  agreed : Observation := .unknown
  registered : Observation := .unknown
  eligibleAsContentOfBenefitingMortgage : Evidence := .unknown
  appliesLegallyToThisCase : Evidence := .unknown
  matchesEnteredContent : Evidence := .unknown
  coverage : ExclusionCoverage := .unknown
  ending : ExclusionEnd := .unknown
  deriving Repr

inductive ExclusionHistory where
  | noneApplicable (verifiedForThisCase : Evidence)
  | enteredClause (clause : DeletionExclusion)
  | unknown | disputed
  deriving Repr

structure StatutoryDeletionCase where
  target : MortgageRef
  benefiting : MortgageRef
  claimant : DeletionClaimant := .unknown
  owner : DeletionOwnerPeriod
  event : DeletionUnion
  anchor : RegistrationAnchor := .unknown
  targetRelativeToBenefiting : RightRank := .unknown
  ranksAtRelevantTimeLegallyDetermined : Evidence := .unknown
  exclusion : ExclusionHistory := .unknown
  deriving Repr

private def StatutoryDeletionCase.common (f : StatutoryDeletionCase) (own : Bool) : Guard :=
  let t := f.target
  let b := f.benefiting
  let refs := [if own then ownMortgageSource else competingDeletionSource]
  .all [t.guard, b.guard,
    .check "Beide Hypothekenbezüge und der Bewertungszeitpunkt betreffen dasselbe Grundstück"
      (t.land.id == b.land.id && same t.asOf b.asOf && (t.id == b.id) == own && (!own || t.securedClaim == b.securedClaim)),
    f.event.scope t refs,
    if own then .top else .all [
      match f.targetRelativeToBenefiting with
      | .senior | .equal => .top
      | .junior => .bottom
      | .unknown => gap "Rang der Zielhypothek im Verhältnis zur begünstigten Hypothek" refs
      | .disputed => premise "Ranglage im maßgeblichen Zeitpunkt ist streitig" .disputed refs,
      premise "Vorrang oder Gleichrang ist für das konkret geprüfte gesetzliche Löschungsverhältnis rechtlich bestimmt"
        f.ranksAtRelevantTimeLegallyDetermined refs]]

private def StatutoryDeletionCase.datedAnchor (f : StatutoryDeletionCase) (own : Bool) : Guard :=
  let t := f.target
  let b := f.benefiting
  let origin := f.anchor.time
  let refs := [if own then ownMortgageSource else competingDeletionSource]
  .all [origin.seen t.asOf "Maßgeblicher rechtlicher Eintragungszeitpunkt ist festgestellt" refs,
    match f.anchor with
    | .originalEntry _ legal => premise "Maßgebliche Eintragung gehört zu der durch den gesetzlichen Anspruch begünstigten Hypothek"
        legal refs
    | .newRankEntry change registered legal =>
      if own then .bottom else .all [
        .check "Eingetragene Rangänderung betrifft dasselbe Grundstück und gerade die zurückgetretene Hypothek"
          (change.retreating == b.id && change.matter.parcel == t.land.id),
        (LandRegisterRank.changeConcurrenceRule change).guard,
        timeTest registered "Eingetragener Zeitpunkt der für § 1179a Absatz 4 entscheidenden Rangänderung" [retreatingEntrySource] fun time =>
          match time.tick? with
          | some x => change.entry.guard "Zeitpunkt derselben tatsächlich eingetragenen Rangänderung" [retreatingEntrySource] fun r =>
              .check "Zeitmarke stimmt mit dem tatsächlichen Eintrag überein" (r.observation.atTime == x)
          | none => gap "Technische Zeitmarke des maßgeblichen Rangänderungseintrags" [retreatingEntrySource],
        premise "Rangänderung ist tatsächlich wirksam und gerade die Zielhypothek erhält den gesetzlich maßgeblichen Rang"
          legal [retreatingEntrySource]]
    | .unknown => gap "Eintragungsanker der begünstigten Hypothek oder der zugeordneten Rangänderung" refs
    | .disputed => premise "Rechtlich maßgebliche Eintragung für den Löschungsanspruch ist streitig" .disputed refs]

private def StatutoryDeletionCase.claimantGuard (f : StatutoryDeletionCase) (own : Bool) : Guard :=
  let m := f.benefiting
  let refs := [if own then ownMortgageSource else competingDeletionSource]
  match f.claimant with
  | .actualCreditor person valid => if own then .bottom else .all [
      .check "Gläubiger an der begünstigten Hypothek ist konkret bezeichnet" !person.isEmpty,
      premise "Die bezeichnete Person ist Gläubiger genau der begünstigten Hypothek" valid refs]
  | .registerBased1163 r specialized absentRegistration => if own then .bottom else .all [
      r.scope m true [registeredBeneficiarySource],
      premise "Bei der begünstigten Hypothek liegt ein Fall des § 1163 vor" specialized [registeredBeneficiarySource],
      premise "Hypothek ist weder für den Eigentümer noch für dessen Rechtsnachfolger im Grundbuch eingetragen"
        absentRegistration [registeredBeneficiarySource]]
  | .ownMortgageRegistered r => if own then r.scope m false refs else .bottom
  | .ownMortgageLetter chain => if !own then .bottom else .all [
      .check "Brieflegitimation nach § 1155 betrifft dieselbe Hypothek, Forderung, dasselbe Grundstück und denselben Bewertungszeitpunkt"
        (chain.mortgage.id == m.id && chain.mortgage.land.id == m.land.id && chain.mortgage.securedClaim == m.securedClaim &&
          same chain.reviewAt m.asOf),
      chain.establishesAppearance]
  | .others => .bottom
  | .unknown => gap "Rechtliche Gläubigerlegitimation am begünstigten Hypothekenrecht" refs
  | .disputed => premise "Gläubigerlegitimation ist streitig" .disputed refs

private def StatutoryDeletionCase.eligibleIntersection? (f : StatutoryDeletionCase) : Option Moment := do
  let original ← f.anchor.time.when?
  let unionStart ← f.event.joined.when?
  let ownerStart ← f.owner.started.when?
  pure (laterOf original (laterOf unionStart ownerStart))

private def StatutoryDeletionCase.determinedIntersection (f : StatutoryDeletionCase) (refs : List String) : Guard :=
  match f.eligibleIntersection? with
  | some time => .all [f.event.contains time refs, f.owner.within f.event f.target f.anchor.time time refs]
  | none =>
    if f.owner.started.when?.isSome || f.event.joined.when?.isSome then gap "Zeitliche Überschneidung von Vereinigung, Eigentum und Eintragungsanker" refs
    else gap "Bezeichnete Eigentümer- und Vereinigungsphasen sind zeitlich zu bestimmen" refs

private def StatutoryDeletionCase.maturity? (f : StatutoryDeletionCase) : Option Moment := do
  let base ← f.eligibleIntersection?
  match f.event.origin with
  | .ordinary _ => some base
  | .notYetArisenUnder1163 occurred _ => do
    let definitive ← occurred.when?
    pure (laterOf base definitive)
  | _ => none

private def StatutoryDeletionCase.originGate (f : StatutoryDeletionCase) : Guard :=
  match f.event.origin with
  | .ordinary legally => premise "Die festgestellte Vereinigung fällt in den grundsätzlichen gesetzlichen Tatbestand"
      legally [competingDeletionSource]
  | .notYetArisenUnder1163 noLaterRise legal => .all [
      noLaterRise.seen f.target.asOf "Erstmaliger verbindlicher Befund, dass die zu sichernde Forderung nicht mehr entstehen wird"
        [neverArisingClaimSource],
      premise "Das Ausbleiben der Forderung ist endgültig und rechtlich einschlägig bestimmt" legal [neverArisingClaimSource]]
  | .temporarilyWithOwnerBeforeLetterHandover proof =>
    match proof with
    | .yes => .bottom
    | .disputed => premise "Grund der Vereinigung nach § 1163 Absatz 2 ist streitig" .disputed [beforeDeliveryNoClaimSource]
    | _ => gap "Eine andere tragfähige Grundlage der Vereinigung ist zu bestimmen" [beforeDeliveryNoClaimSource]
  | .outsideScope => .bottom
  | .unknown => gap "Gesetzlicher Grund der Vereinigung einschließlich der Fallgruppen nach § 1163" [neverArisingClaimSource, beforeDeliveryNoClaimSource]
  | .disputed => premise "Rechtlicher Grund der Vereinigung ist streitig" .disputed [neverArisingClaimSource, beforeDeliveryNoClaimSource]

private def DeletionExclusion.agreement (r : DeletionExclusion) (f : StatutoryDeletionCase) : Guard :=
  let refs := [deletionExclusionOptionSource]
  .all [f.benefiting.guard, f.target.guard,
    .check "Ausschluss ist als Inhalt der genau bezeichneten begünstigten Hypothek vorgesehen"
      (!r.id.isEmpty && r.beneficiaryMortgage == f.benefiting.id && r.parcel == f.target.land.id &&
        r.parcel == f.benefiting.land.id),
    premise "Für den Gläubiger dieser Hypothek kommt der im Gesetz bezeichnete Löschungsanspruch in Betracht"
      r.eligibleAsContentOfBenefitingMortgage refs,
    r.agreed.seen f.target.asOf "Rechtlich einschlägige Vereinbarung eines Ausschlusses ist festgestellt" refs]

private def DeletionExclusion.entry (r : DeletionExclusion) (f : StatutoryDeletionCase) : Guard :=
  let refs := [deletionExcludedRegisterSource]
  .all [r.agreement f,
    .check "Eintragung benennt alle betroffenen Hypotheken in dieser Abrede bestimmt und eindeutig"
      (!r.registersAgainst.isEmpty && r.registersAgainst.all (fun n => !n.isEmpty) &&
        r.registersAgainst.eraseDups.length == r.registersAgainst.length),
    r.registered.seen f.target.asOf "Ausschluss mit genauem Inhalt ist eingetragen" refs,
    timing r.agreed r.registered Moment.noLaterThan "Die Eintragung ist der Ausschlussvereinbarung zeitlich zugeordnet" refs,
    premise "Grundbucheintragung und gegebenenfalls wirksame Bezugnahme geben den hier wiedergegebenen Inhalt zutreffend wieder"
      r.matchesEnteredContent refs]

private def DeletionExclusion.covers (r : DeletionExclusion) (f : StatutoryDeletionCase) : Guard :=
  let refs := [deletionExcludedRegisterSource, deletionPartialExclusionSource]
  .all [.check "Der konkret zu beurteilende Löschungsanspruch betrifft eine im Ausschluss bezeichnete Hypothek"
      (r.registersAgainst.contains f.target.id),
    match r.coverage with
    | .allUnions => .top
    | .limited included _ => premise "Diese Vereinigung gehört rechtlich zum vereinbarten eingeschränkten Ausschlussumfang" included refs
    | .unknown => gap "Reichweite des eingetragenen Ausschlusses für die konkret untersuchte Vereinigung" refs
    | .disputed => premise "Reichweite des eingetragenen Ausschlusses ist streitig" .disputed refs]

def registeredExclusionRules (f : StatutoryDeletionCase) (r : DeletionExclusion) : List (Branch String) :=
  let limit := match r.coverage with
    | .limited .. => Guard.top
    | .allUnions => .bottom
    | .unknown => gap "Ausschluss ist möglicherweise auf einen bestimmten Vereinigungsfall beschränkt" [deletionPartialExclusionSource]
    | .disputed => premise "Beschränkter Umfang des vereinbarten Ausschlusses ist streitig" .disputed [deletionPartialExclusionSource]
  let reference := match r.coverage with
    | .limited _ (some instrument) => .check "Zur näheren Bezeichnung der Fälle ist eine konkrete Eintragungsbewilligung in Bezug genommen"
        !instrument.isEmpty
    | .limited _ none | .allUnions => .bottom
    | .unknown => gap "Bezugnahme für einen beschränkten eingetragenen Ausschluss" [deletionExclusionReferenceSource]
    | .disputed => premise "Bezugnahme ist streitig" .disputed [deletionExclusionReferenceSource]
  [branch "1179a-deletion-exclusion-may-be-agreed-as-content-of-benefited-mortgage" [deletionExclusionOptionSource] r.id
    "Der gesetzliche Löschungsanspruch kann für diese Hypothek als Inhalt des begünstigten Rechts durch Vereinbarung ausgeschlossen werden."
    (r.agreement f) r.agreed,
   branch "1179a-deletion-exclusion-may-be-limited-to-specified-union" [deletionPartialExclusionSource] r.id
    "Die Ausschlussvereinbarung kann auf beurteilte bestimmte Fälle der Vereinigung beschränkt sein."
    (.all [r.agreement f, limit]) r.agreed,
   branch "1179a-deletion-exclusion-is-registered-with-affected-mortgages" [deletionExcludedRegisterSource] r.id
    "Der rechtlich zugeordnete Ausschluss bezeichnet im Grundbuch die ganz oder teilweise erfassten Hypotheken."
    (r.entry f) r.registered,
   branch "1179a-limited-exclusion-refers-to-identified-authorisation" [deletionExclusionReferenceSource] r.id
    "Der beschränkt eingetragene Ausschluss nimmt zur näheren Bezeichnung der Fälle auf eine konkret zugeordnete Eintragungsbewilligung Bezug."
    (.all [r.entry f, limit, reference]) r.registered]

private def previousOnly (u : DeletionUnion) (lift : Observation) (refs : List String) : Guard :=
  let closed := match u.history with
  | .ended stop legally => .all [
      timing u.joined stop strictlyBefore "Die frühere Vereinigung hat tatsächlich bestanden" refs,
      timing stop lift Moment.noLaterThan "Frühere Vereinigung ist spätestens bei Aufhebung des Ausschlusses beendet" refs,
      premise "Das beurteilte Ende beendet rechtlich genau diese frühere Vereinigung" legally refs]
  | .continuedThrough confirmed _ =>
    timeTest lift "Zeitpunkt der Aufhebung des Ausschlusses" refs fun atTime =>
      if atTime.noLaterThan confirmed then .deny (u.contains atTime refs)
      else gap "Maßgebliches Ende der Vereinigung relativ zur Aufhebung des Ausschlusses" refs
  | .unknown => gap "Die Vereinigung bestand möglicherweise ausschließlich vor Aufhebung des Ausschlusses" refs
  | .disputed => premise "Ende der historisch erfassten Vereinigung ist streitig" .disputed refs
  .all [timing u.joined lift strictlyBefore "Die Vereinigung hat vor der Aufhebung des Ausschlusses begonnen" refs, closed]

structure RestrictionEffect where
  allowed : Guard
  effectAt : Observation := .unknown
  deriving Repr

private def StatutoryDeletionCase.restrictions (f : StatutoryDeletionCase) : RestrictionEffect :=
  let grounds := [deletionExcludedRegisterSource, historicalExclusionSource]
  let initial := f.maturity?.map Observation.occurred |>.getD .unknown
  match f.exclusion with
  | .noneApplicable proved => ⟨complete "Ein im konkreten Fall einschlägiger vereinbarter Ausschluss ist vollständig geprüft und ausgeschlossen"
      proved grounds, initial⟩
  | .unknown => ⟨gap "Etwa vereinbarter einschlägiger Ausschluss des Löschungsanspruchs" grounds, .unknown⟩
  | .disputed => ⟨premise "Ausschluss des Löschungsanspruchs ist streitig" .disputed grounds, .unknown⟩
  | .enteredClause r =>
    let registered := r.entry f
    let relevant := r.covers f
    let active := Guard.all [registered,
      premise "Eingetragener Ausschluss gilt mit diesem Inhalt im geprüften Anspruchsverhältnis" r.appliesLegallyToThisCase grounds]
    if !(registered.established) then
      ⟨if registered.premises.any (·.evidence == .disputed) then premise "Maßgeblicher Ausschlusseintrag ist streitig" .disputed grounds
        else gap "Gültigkeit und Zuordnung der Ausschlusseintragung sind noch zu bestimmen" grounds, .unknown⟩
    else if relevant.established false then ⟨.all [registered, .deny relevant], initial⟩
    else if r.appliesLegallyToThisCase == .no then
      ⟨.all [registered, .deny (premise "Eingetragener Ausschluss gilt im geprüften Anspruchsverhältnis"
        r.appliesLegallyToThisCase grounds)], initial⟩
    else if !relevant.established then ⟨relevant, .unknown⟩
    else
      let matchTime := match r.registered.when?, f.maturity? with
        | some reg, some first => if reg.noLaterThan first then Guard.top
            else gap "Rechtswirkung eines erst nach dem möglichen Anspruchsbeginn eingetragenen Ausschlusses" grounds
        | _, _ => gap "Zeitliche Relevanz der Ausschlusseintragung für diesen Anspruch" grounds
      let current := Guard.all [active, matchTime]
      if !current.established then ⟨.all [current, gap "Rechtliche Einordnung des Ausschlusses für diesen konkreten historischen Vorgang" grounds], .unknown⟩
      else match r.ending with
      | .stillEffective confirmed => ⟨.deny (complete "Der einschlägige Ausschluss gilt weiterhin" confirmed grounds), initial⟩
      | .unknown => ⟨gap "Fortbestand oder Aufhebung des eingetragenen Ausschlusses" grounds, .unknown⟩
      | .disputed => ⟨premise "Fortbestand des eingetragenen Ausschlusses ist streitig" .disputed grounds, .unknown⟩
      | .lifted date legally =>
        let lifted := Guard.all [date.seen f.target.asOf "Ausschluss ist für diese Hypothek aufgehoben" grounds,
          timing r.registered date Moment.noLaterThan "Wirksame Aufhebung liegt nach dem Eintrag des Ausschlusses" grounds,
          premise "Aufhebung des Ausschlusses ist nach Grundbuchstand und Rechtsgrund wirksam" legally grounds]
        let compareUnion := timeTest date "Zeitpunkt der rechtlich geprüften Aufhebung" grounds fun time =>
          .any [timing date f.event.joined Moment.noLaterThan "Vereinigung beginnt erst bei oder nach der Aufhebung" grounds,
            f.event.contains time grounds]
        let effective := match date.when?, f.maturity? with
          | some release, some orig => Observation.occurred (laterOf release orig)
          | _, _ => .unknown
        ⟨.all [lifted, .deny (previousOnly f.event date grounds), compareUnion], effective⟩

private def StatutoryDeletionCase.base (f : StatutoryDeletionCase) (own : Bool) : Guard :=
  let refs := [if own then ownMortgageSource else competingDeletionSource]
  .all [f.common own, f.datedAnchor own, f.claimantGuard own, f.determinedIntersection refs]

private def StatutoryDeletionCase.ground (f : StatutoryDeletionCase) (own : Bool) : Guard :=
  let adjusted := f.restrictions
  .all [f.base own, f.originGate, adjusted.allowed,
    if adjusted.allowed.established then
      adjusted.effectAt.seen f.target.asOf "Zeitpunkt des rechtlichen Anspruchsbeginns ist erreicht"
        [if own then ownMortgageSource else competingDeletionSource]
    else .top]

private def StatutoryDeletionCase.primaryReferences (f : StatutoryDeletionCase) (own : Bool) : List String :=
  let direct := if own then [ownMortgageSource] else [competingDeletionSource]
  let succession := match f.owner.ownership with | .byParticularSuccession .. => [particularSuccessionSource] | _ => []
  let origin := match f.event.origin with
    | .notYetArisenUnder1163 .. => [neverArisingClaimSource]
    | .temporarilyWithOwnerBeforeLetterHandover .. => [beforeDeliveryNoClaimSource]
    | _ => []
  let anchor := match f.anchor with | .newRankEntry .. => [retreatingEntrySource] | _ => []
  let claimant := match f.claimant with
    | .registerBased1163 .. => [registeredBeneficiarySource]
    | .ownMortgageLetter .. => [MortgageTransferAndLetterReliance.chainSource]
    | _ => []
  let clause := match f.exclusion with | .enteredClause _ => [deletionExcludedRegisterSource] | _ => []
  direct ++ (if own then [ownMortgageReferencesSource] else []) ++ succession ++ origin ++ anchor ++ claimant ++ clause

def statutoryDeletionRules (f : StatutoryDeletionCase) (own : Bool) : List (Branch String) :=
  let refs := f.primaryReferences own
  let root := if own then "1179b" else "1179a"
  let t := f.target
  let subject := t.id ++ ", verpflichtet: " ++ f.owner.party
  let adjusted := f.restrictions
  let holds := f.ground own
  let base := f.base own
  let delayed := match f.event.origin with
    | .notYetArisenUnder1163 .. => f.originGate
    | .ordinary _ | .temporarilyWithOwnerBeforeLetterHandover .. | .outsideScope => .bottom
    | .unknown => gap "Endgültiges Ausbleiben der gesicherten Forderung im § 1163-Fall" [neverArisingClaimSource]
    | .disputed => premise "Fallgruppe des späteren Ausbleibens ist streitig" .disputed [neverArisingClaimSource]
  let waiting := match f.event.origin with
    | .temporarilyWithOwnerBeforeLetterHandover proof =>
      premise "Die Vereinigung ist im Sinne des § 1163 Absatz 2 nur bei noch fehlender Briefübergabe eingetreten" proof [beforeDeliveryNoClaimSource]
    | .ordinary _ | .notYetArisenUnder1163 .. | .outsideScope => .bottom
    | .unknown => gap "Bedeutung einer noch fehlenden Briefübergabe für die konkrete Vereinigung" [beforeDeliveryNoClaimSource]
    | .disputed => premise "Maßgebliche Vereinigung vor Briefübergabe ist streitig" .disputed [beforeDeliveryNoClaimSource]
  let noRevival := match f.exclusion with
    | .enteredClause r => match r.ending with
      | .lifted lifted verified => .all [r.entry f, r.covers f,
        premise "Ausschluss galt rechtlich für die betroffene frühere Vereinigung" r.appliesLegallyToThisCase [historicalExclusionSource],
        timing r.registered lifted Moment.noLaterThan "Die Aufhebung des Ausschlusses erfolgt nach seiner Eintragung" [historicalExclusionSource],
        lifted.seen t.asOf "Belegte Aufhebung des Ausschlusses" [historicalExclusionSource],
        premise "Einschlägiger eingetragener Ausschluss ist wirksam aufgehoben" verified [historicalExclusionSource],
        previousOnly f.event lifted [historicalExclusionSource]]
      | .stillEffective _ => .bottom
      | .unknown => gap "Aufhebung des einschlägigen Ausschlusses" [historicalExclusionSource]
      | .disputed => premise "Aufhebung des Ausschlusses ist streitig" .disputed [historicalExclusionSource]
    | .noneApplicable _ => .bottom
    | .unknown => gap "Früherer Ausschluss und seine spätere Aufhebung" [historicalExclusionSource]
    | .disputed => premise "Früherer Ausschluss ist streitig" .disputed [historicalExclusionSource]
  let liftedTime := match f.exclusion with
    | .enteredClause r => match r.ending with | .lifted date _ => date | _ => .unknown
    | _ => .unknown
  let ownerRule := match f.owner.ownership with
    | .byParticularSuccession .. => f.owner.anchorGuard f.anchor.time [particularSuccessionSource]
    | .atOriginalOrAdjustedAnchor _ => .bottom
    | .unknown | .otherSuccession => gap "Rechtlich beurteilte Sondernachfolge nach maßgeblicher Eintragung" [particularSuccessionSource]
    | .disputed => premise "Sondernachfolge ist streitig" .disputed [particularSuccessionSource]
  [branch (root ++ "-statutory-deletion-claim-arose") refs subject
    s!"{f.claimant.name} kann gegenüber {f.owner.party} die Löschung der konkret bezeichneten Hypothek wegen der erfassten Vereinigung beanspruchen."
    holds adjusted.effectAt,
   branch (root ++ "-against-each-owner-for-qualifying-union-in-own-period") (particularSuccessionSource :: refs) subject
    "Nach Sondernachfolge wird gerade diese Eigentümerperson für die Vereinigung während ihrer eigenen Eigentümerphase verpflichtet."
    (.all [holds, ownerRule]) adjusted.effectAt,
   branch (root ++ "-deletion-claim-is-protected-as-by-simultaneous-notice") (equivalentNoticeSource :: refs) subject
    "Dieser gesetzliche Löschungsanspruch ist so geschützt, als sei die Vormerkung zugleich mit dem rechtlich maßgeblichen Eintragungsanker eingetragen worden."
    holds f.anchor.time,
   branch (root ++ "-never-arising-claim-now-permits-deletion-for-prior-unions") (neverArisingClaimSource :: refs) subject
    "Der endgültige Ausfall der zu sichernden Forderung ermöglicht Löschung auch für bereits früher bestehende, rechtlich erfasste Vereinigungen."
    (.all [holds, delayed]) adjusted.effectAt,
   branch (root ++ "-temporary-owner-holding-before-handover-does-not-create-claim") (beforeDeliveryNoClaimSource :: refs) subject
    "Die für § 1163 Absatz 2 festgestellte Vereinigung vor qualifizierter Briefübergabe begründet diesen gesetzlichen Löschungsanspruch nicht."
    (.all [base, waiting]) f.event.joined,
   branch (root ++ "-lifting-exclusion-does-not-revive-closed-union") (historicalExclusionSource :: refs) subject
    "Die Aufhebung des früheren Ausschlusses begründet für diese schon abgeschlossene Vereinigung keinen Löschungsanspruch."
    (.all [base, noRevival]) liftedTime] ++
  if own then [] else
    [branch "1179a-registered-creditor-may-claim-in-1163-case" (registeredBeneficiarySource :: refs) subject
      "Im belegten § 1163-Fall der begünstigten Hypothek steht der Löschungsanspruch dem eingetragenen Gläubiger oder seinem Rechtsnachfolger zu."
      (.all [holds, match f.claimant with | .registerBased1163 .. => .top | _ => .bottom]) adjusted.effectAt,
     branch "1179a-effective-rank-change-entry-is-the-reference-time" (retreatingEntrySource :: refs) subject
      "Wegen des nachgewiesenen Rangrücktritts ist der Eintrag der Rangänderung der rechtlich maßgebliche Bezugspunkt."
      (.all [base, match f.anchor with | .newRankEntry .. => .top | _ => .bottom]) f.anchor.time]

private def day (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip 2028 m d, 0⟩
private def happened (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Observation := .occurred (day m d)
private def t (m : Moment) : Tick := m.tick?.getD 0
private def mark (name : String) (m : Moment) : PerformanceBreach.Occurrence := ⟨name, t m, .yes⟩
private def saved (a : α) : PerformanceBreach.Record α := ⟨some a, .yes⟩
private def findBranch (bs : List (Branch String)) (id : String) : Option (Branch String) := bs.find? (·.id == id)
private def supported (bs : List (Branch String)) (id : String) : Bool := ((findBranch bs id).map (·.supported)).getD false
private def refuted (bs : List (Branch String)) (id : String) : Bool := ((findBranch bs id).map (·.guard.established false)).getD false
private def openBy (bs : List (Branch String)) (id : String) : Bool :=
  ((findBranch bs id).map (fun b => !b.supported && !(b.guard.established false))).getD false
private def eventOf (bs : List (Branch String)) (id : String) : Option Tick := (findBranch bs id).bind (·.eventAt)

private def now := day 8 20
private def property := "Grundstück P"
private def owner := "Ada"
private def target : MortgageRef := ⟨"Hypothek Hoch", ⟨property, .land⟩, owner, "Bank B", "Forderung F1", .yes, now⟩
private def beneficiary : MortgageRef := { target with id := "Hypothek Tief", creditor := "Kai", securedClaim := "Forderung F2" }
private def security : ArrearsSecurity := ⟨target, "Einzelhaftung Z", "Rückständige Zinsen Z", ⟨930, "Cent"⟩, .interestArrears .yes, .yes⟩
private def thirdRight : ArrearsThirdRight := ⟨"Pfandrecht D", "Ina", target.id, security.id, security.ancillaryClaim, .yes⟩
private def snapshot (time : Observation) (entries : List ArrearsThirdRight) : ThirdRightSnapshot :=
  ⟨target.id, security.ancillaryClaim, time, entries, .yes⟩
private def withNoThird : ArrearsUnion := ⟨security, owner, happened 3 2, .yes, .yes, snapshot (happened 3 2) []⟩
private def withThird : ArrearsUnion := { withNoThird with thirdRightsAtUnion := snapshot withNoThird.joinedAt [thirdRight] }
private def cleared : SubsequentClearance := ⟨happened 3 20, snapshot (happened 3 20) [], .yes, .yes⟩
private def waiver : ArrearsWaiver :=
  { id := "Verzicht V", security, creditor := target.creditor, declaringTime := happened 4 2, ownerReceived := owner
    benefitingPerson := owner, legalEffectAt := happened 4 2, thirdRightsCutoff := happened 4 2
    applicableCutoffLegallyDetermined := .yes, bothPartyRolesAtDeclaration := .yes, actuallyDeclaredToOwner := .yes
    benefitRecipientLegallyDesignated := .yes, otherwiseIndependentlyEffective := .yes, thirdRights := snapshot (happened 4 2) []
    allConsentsReviewed := .yes }
private def consent : ArrearsConsent := ⟨waiver.id, thirdRight.right, thirdRight.claim, thirdRight.holder, owner, happened 4 1, .yes⟩
private def withConsent : ArrearsWaiver := { waiver with
  thirdRights := snapshot waiver.thirdRightsCutoff [thirdRight]
  consents := [consent] }
private def wrongConsent := { withConsent with consents := [{ consent with toward := "Unbeteiligte Person" }] }

private def undertaking : PriorityNotice.Claim := ⟨"Löschungsversprechen S", "Kai", owner,
  .landRight property target.id, target.id, .extinguish, .conditional, .yes, .yes⟩
private def easement : QualifyingLandRight := ⟨"Dienstbarkeit Q", property, "Kai", .otherLandRight, .junior, .yes⟩
private def promised : ContractualDeletionCase := ⟨target, undertaking, happened 3 1, .yes, .yes, .existingOtherRight easement .yes⟩
private def promiseOfTransfer : PurchaserEntitlement := ⟨"Übereignungsanspruch U", "Kai", .acquisitionOfParcel property .yes,
  .futureAndConditional, .yes⟩
private def futurePromise : ContractualDeletionCase := { promised with interestAtProposedEntry := .rightOrOwnershipClaim promiseOfTransfer }
private def reg := "Grundbuchamt G"
private def actualNotice : PriorityNotice.Notice :=
  { id := "Vormerkung V", claim := undertaking, affectedHolderAtEntry := owner, registry := reg, registryCompetent := .yes
    entry := saved ⟨mark "Eintrag" (day 4 4), "Vormerkung V", undertaking.id, reg, undertaking.target, undertaking.originalCreditor, .yes⟩
    authorization := saved ⟨mark "Bewilligung" (day 4 1), "Vormerkung V", undertaking.id, owner, undertaking.target, "Bewilligung U", .yes⟩ }

private def ownerPeriod : DeletionOwnerPeriod :=
  ⟨property, owner, happened 1 4, .atOriginalOrAdjustedAnchor .yes, .continuedThrough now .yes, .yes⟩
private def followingOwner : DeletionOwnerPeriod :=
  ⟨property, "Bea", happened 5 1, .byParticularSuccession owner .yes, .continuedThrough now .yes, .yes⟩
private def union : DeletionUnion :=
  ⟨"Vereinigung V", target.id, property, owner, happened 4 2, .continuedThrough now .yes, .ordinary .yes, .yes⟩
private def closedUnion := { union with history := .ended (happened 4 20) .yes }
private def deletion : StatutoryDeletionCase :=
  ⟨target, beneficiary, .actualCreditor "Kai" .yes, ownerPeriod, union, .originalEntry (happened 3 10) .yes,
    .senior, .yes, .noneApplicable .yes⟩
private def oldOwnerClaim := { deletion with
  target := { target with owner := followingOwner.party }
  benefiting := { beneficiary with owner := followingOwner.party }
  owner := { ownerPeriod with history := .ended (happened 5 1) .yes }
  event := closedUnion }
private def newOwnerOldUnion := { oldOwnerClaim with owner := followingOwner }
private def newOwnerTheirUnion := { deletion with
  target := { target with owner := followingOwner.party }
  benefiting := { beneficiary with owner := followingOwner.party }
  owner := followingOwner
  event := { union with ownerAndMortgageHolder := followingOwner.party, joined := happened 5 16 } }
private def afterDefinitiveAppears := { deletion with event := { closedUnion with
  origin := .notYetArisenUnder1163 (happened 5 25) .yes } }
private def neverDefinitive := { deletion with event := { closedUnion with
  origin := .notYetArisenUnder1163 .unknown .unknown } }
private def waitingForPaper := { deletion with event := { union with origin := .temporarilyWithOwnerBeforeLetterHandover .yes } }

private def book (m : MortgageRef) (who : String) : LandRegisterPresumptions.BookSnapshot :=
  ⟨.landRight property m.id, reg, mark "Grundbuchstand" now, t now, .entered who "Eintragung laut Grundbuch", .yes⟩
private def claimantOf (m : MortgageRef) (r claim : String) : RegisteredClaimant := ⟨book m r, claim, r, .yes⟩
private def registered1163 : StatutoryDeletionCase := { deletion with
  claimant := .registerBased1163 (claimantOf beneficiary "Frühere Bank" "Nachfolgerin") .yes .yes }
private def sameRight : StatutoryDeletionCase := { deletion with
  benefiting := target
  claimant := .ownMortgageRegistered (claimantOf target "Bank B" "Bank B") }
private def genuineChain : MortgageTransferAndLetterReliance.CertificateChain :=
  ⟨target, reg, "Brief B", book target "Bank B", "Bank B", "Carlsen", now, .principal, .yes, .yes, .yes,
    [⟨"Abtretungsurkunde U", target.id, property, target.securedClaim, "Brief B", "Bank B", "Carlsen",
      happened 3 7, happened 3 8, .certifiedAssignment .yes⟩]⟩
private def briefHolder := { sameRight with claimant := .ownMortgageLetter genuineChain }
private def block : DeletionExclusion :=
  ⟨"Ausschluss A", beneficiary.id, property, [target.id], happened 2 3, happened 3 1,
    .yes, .yes, .yes, .limited .yes (some "Bewilligung E"), .stillEffective .yes⟩
private def lifting := { block with ending := .lifted (happened 5 1) .yes }
private def oldUnionAfterLift := { oldOwnerClaim with exclusion := .enteredClause lifting }
private def continuingUnionAfterLift := { deletion with exclusion := .enteredClause lifting }
private def firstUnionAfterLift := { deletion with event := { union with joined := happened 5 20 }, exclusion := .enteredClause lifting }
private def uncoveredUnion := { deletion with exclusion := .enteredClause { block with
  coverage := .limited .no (some "Bewilligung E") } }
private def rankMatter : LandRegisterTransactions.Matter := ⟨"Rangänderung R", property, "Kai", "Bank B", reg, .yes, t now⟩
private def recordedRankChange : LandRegisterRank.RankChange :=
  { matter := rankMatter, retreating := beneficiary.id, advancing := target.id, kind := .mortgage, originalRanksEstablished := .yes
    agreement := saved ⟨mark "Rangvereinbarung" (day 3 2), rankMatter.id, beneficiary.id, target.id, "Kai", "Bank B", .yes⟩
    entry := saved ⟨mark "Rangänderung eingetragen" (day 4 10), rankMatter.id, reg, .entry, .yes⟩
    continuingAgreementAtCompletion := .yes }
private def newlyJunior := { deletion with anchor := .newRankEntry recordedRankChange (happened 4 10) .yes }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem arrearsUnionDistinguishesProtectionAndActualLaterExtinction :
    supported (arrearsUnionRules withNoThird) "1178-arrears-security-expires-at-union" = true ∧
    refuted (arrearsUnionRules withThird) "1178-arrears-security-expires-at-union" = true ∧
    supported (arrearsUnionRules withThird) "1178-existing-third-right-prevents-extinction-at-union" = true ∧
    (arrearsExtinctionAfterThirdRightsRule withThird cleared).eventAt = (day 3 20).tick? ∧
    (arrearsExtinctionAfterThirdRightsRule withThird { cleared with sameUnionContinuesAtClearance := .no }).supported = false ∧
    openBy (arrearsUnionRules { withNoThird with thirdRightsAtUnion := { withNoThird.thirdRightsAtUnion with reviewedAllRelevant := .no } })
      "1178-arrears-security-expires-at-union" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem waiverWithThirdRightRequiresCorrectConsentWithoutRegistryFiction :
    supported (arrearsWaiverRules waiver) "1178-waiver-of-arrears-security-effective-with-owner-declaration" = true ∧
    supported (arrearsWaiverRules withConsent) "1178-effective-third-consent-is-irrevocable" = true ∧
    supported (arrearsWaiverRules withConsent) "1178-waiver-of-arrears-security-effective-with-owner-declaration" = true ∧
    refuted (arrearsWaiverRules wrongConsent) "1178-waiver-of-arrears-security-effective-with-owner-declaration" = true ∧
    refuted (arrearsWaiverRules { withConsent with consents := [] }) "1178-waiver-of-arrears-security-effective-with-owner-declaration" = true ∧
    openBy (arrearsWaiverRules { withConsent with consents := [], allConsentsReviewed := .no })
      "1178-waiver-of-arrears-security-effective-with-owner-declaration" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem promiseProtectsOtherRightsAndFutureTitleClaimsAtActualEntry :
    supported (contractualDeletionRules promised) "1179-standing-because-different-equal-or-junior-right" = true ∧
    refuted (contractualDeletionRules { promised with interestAtProposedEntry := .existingOtherRight { easement with kind := .landCharge } .yes })
      "1179-deletion-promise-may-be-secured-by-notice" = true ∧
    supported (contractualDeletionRules futurePromise) "1179-future-or-conditional-entitlement-qualifies" = true ∧
    (contractualNoticeEntryRule futurePromise actualNotice (happened 4 4)).supported = true ∧
    (contractualNoticeEntryRule futurePromise actualNotice (happened 4 5)).guard.established false = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem statutoryClaimFollowsLegalOwnershipPeriodAndSeparateRegistrationAnchor :
    eventOf (statutoryDeletionRules deletion false) "1179a-statutory-deletion-claim-arose" = (day 4 2).tick? ∧
    eventOf (statutoryDeletionRules deletion false) "1179a-deletion-claim-is-protected-as-by-simultaneous-notice" = (day 3 10).tick? ∧
    eventOf (statutoryDeletionRules { deletion with event := { union with joined := happened 2 20 } } false)
      "1179a-statutory-deletion-claim-arose" = (day 3 10).tick? ∧
    supported (statutoryDeletionRules oldOwnerClaim false) "1179a-statutory-deletion-claim-arose" = true ∧
    refuted (statutoryDeletionRules newOwnerOldUnion false) "1179a-statutory-deletion-claim-arose" = true ∧
    supported (statutoryDeletionRules newOwnerTheirUnion false) "1179a-against-each-owner-for-qualifying-union-in-own-period" = true ∧
    eventOf (statutoryDeletionRules newlyJunior false) "1179a-statutory-deletion-claim-arose" = (day 4 10).tick? := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem section1163AffectsClaimMaturityAndIndependentStanding :
    eventOf (statutoryDeletionRules afterDefinitiveAppears false) "1179a-statutory-deletion-claim-arose" = (day 5 25).tick? ∧
    openBy (statutoryDeletionRules neverDefinitive false) "1179a-statutory-deletion-claim-arose" = true ∧
    supported (statutoryDeletionRules waitingForPaper false) "1179a-temporary-owner-holding-before-handover-does-not-create-claim" = true ∧
    refuted (statutoryDeletionRules waitingForPaper false) "1179a-statutory-deletion-claim-arose" = true ∧
    supported (statutoryDeletionRules registered1163 false) "1179a-registered-creditor-may-claim-in-1163-case" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem effectiveExclusionAndLiftDistinguishPastContinuingAndFutureUnions :
    supported (registeredExclusionRules deletion block) "1179a-limited-exclusion-refers-to-identified-authorisation" = true ∧
    refuted (statutoryDeletionRules { deletion with exclusion := .enteredClause block } false) "1179a-statutory-deletion-claim-arose" = true ∧
    refuted (statutoryDeletionRules oldUnionAfterLift false) "1179a-statutory-deletion-claim-arose" = true ∧
    supported (statutoryDeletionRules oldUnionAfterLift false) "1179a-lifting-exclusion-does-not-revive-closed-union" = true ∧
    eventOf (statutoryDeletionRules continuingUnionAfterLift false) "1179a-statutory-deletion-claim-arose" = (day 5 1).tick? ∧
    eventOf (statutoryDeletionRules firstUnionAfterLift false) "1179a-statutory-deletion-claim-arose" = (day 5 20).tick? ∧
    eventOf (statutoryDeletionRules uncoveredUnion false) "1179a-statutory-deletion-claim-arose" = (day 4 2).tick? := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem ownMortgageRequiresRegisteredOrLetterStandingAndUsesOnlyListedAnalogies :
    supported (statutoryDeletionRules sameRight true) "1179b-statutory-deletion-claim-arose" = true ∧
    supported (statutoryDeletionRules briefHolder true) "1179b-statutory-deletion-claim-arose" = true ∧
    refuted (statutoryDeletionRules { sameRight with claimant := registered1163.claimant } true) "1179b-statutory-deletion-claim-arose" = true ∧
    refuted (statutoryDeletionRules { sameRight with anchor := newlyJunior.anchor } true) "1179b-statutory-deletion-claim-arose" = true ∧
    supported (statutoryDeletionRules { sameRight with event := waitingForPaper.event } true)
      "1179b-temporary-owner-holding-before-handover-does-not-create-claim" = true := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  { id := "HL-" ++ id, description, findings, asOf := now.tick? }

def package : Package where
  id := "mortgage-arrears-and-deletion"
  title := "Hypothekennebenleistungen und vertragliche oder gesetzliche Löschung"
  cases := [
    demo "1178-ARREARS-WITHOUT-THIRD-RIGHT"
      "Hypothek für die rückständige Einzelleistung und Eigentum vereinigen sich. Am einzelnen Anspruch besteht nach vollständiger Prüfung kein Drittrecht."
      (arrearsUnionRules withNoThird),
    demo "1178-THIRD-RIGHT-PRESERVES-ARREARS-SECURITY"
      "Ein belegtes Pfandrecht an der konkreten Einzelleistung besteht bei der Vereinigung."
      (arrearsUnionRules withThird),
    demo "1178-SECURITY-EXPIRES-AFTER-LAST-PROTECTION"
      "Das Pfandrecht war bei der Vereinigung wirksam. Am 20. März endet der Drittrechtsschutz nachweislich erstmals, während dieselbe Vereinigung fortbesteht."
      (arrearsUnionRules withThird ++ [arrearsExtinctionAfterThirdRightsRule withThird cleared]),
    demo "1178-PROTECTION-STATUS-OPEN"
      "Die Übersicht über Drittrechte an der Einzelleistung ist unvollständig."
      (arrearsUnionRules { withNoThird with thirdRightsAtUnion := { withNoThird.thirdRightsAtUnion with reviewedAllRelevant := .no } }),
    demo "1178-REIMBURSABLE-COSTS"
      "Die bezifferte Hypothekenhaftung betrifft Kosten, die dem Gläubiger zu erstatten sind. Ein Drittrecht am Kostenanspruch ist ausgeschlossen."
      (let costs : ArrearsSecurity := { security with kind := .reimbursableCosts .yes }
       arrearsUnionRules { withNoThird with security := costs }),
    demo "1178-SINGLE-WAIVER-WITHOUT-REGISTER"
      "Die wirksame Erklärung zur Hypothek für den fälligen Leistungsanspruch ist gegenüber der Eigentümerin erfolgt. Ein zustimmungsberechtigtes Drittrecht ist ausgeschlossen."
      (arrearsWaiverRules waiver),
    demo "1178-CONSENT-TO-BENEFICIARY"
      "Das Pfandrecht an der Einzelleistung besteht. Ina stimmt dem Verzicht gegenüber der rechtlich begünstigten Person wirksam zu."
      (arrearsWaiverRules withConsent),
    demo "1178-CONSENT-OTHER-RECIPIENT"
      "Ina erklärt die Zustimmung zu demselben Verzicht nur gegenüber einer fremden, rechtlich nicht begünstigten Person."
      (arrearsWaiverRules wrongConsent),
    demo "1178-CONSENT-OPEN"
      "Das konkrete Drittrecht ist festgestellt. Zustimmungen hierzu sind noch nicht vollständig erhoben."
      (arrearsWaiverRules { withConsent with consents := [], allConsentsReviewed := .no }),
    demo "1178-WAIVER-DECLARATION-AFTER-PROPOSED-EFFECT"
      "Die Wirkung des Verzichts soll ein früheres Datum als die tatsächliche Erklärung erhalten."
      (arrearsWaiverRules { withConsent with legalEffectAt := happened 3 28 }),
    demo "1179-OTHER-JUNIOR-RIGHT-QUALIFIES"
      "Ada hat die Löschung bei Vereinigung versprochen. Kai hat eine nachrangige Dienstbarkeit an genau diesem Grundstück."
      (contractualDeletionRules promised),
    demo "1179-OTHER-EQUAL-RIGHT-QUALIFIES"
      "Das zugrunde liegende andere dingliche Recht steht mit der konkret bezeichneten Hypothek im gleichen Rang."
      (contractualDeletionRules { promised with interestAtProposedEntry := .existingOtherRight { easement with rankRelativeToMortgage := .equal } .yes }),
    demo "1179-SENIOR-OTHER-RIGHT-EXCLUDED"
      "Die im Übrigen zugeordnete Dienstbarkeit steht im Vorrang."
      (contractualDeletionRules { promised with interestAtProposedEntry := .existingOtherRight { easement with rankRelativeToMortgage := .senior } .yes }),
    demo "1179-LAND-CHARGE-EXCLUDED-AS-OTHER-RIGHT"
      "Das als Sicherungsgrund angeführte Recht ist eine Grundschuld."
      (contractualDeletionRules { promised with interestAtProposedEntry := .existingOtherRight { easement with kind := .landCharge } .yes }),
    demo "1179-FUTURE-CONDITIONAL-CONVEYANCE-CLAIM"
      "Das Sicherungsinteresse folgt aus einem künftigen und bedingten Anspruch auf Übertragung desselben Grundstücks. Ein wirksamer Vormerkungseintrag ist gesondert belegt."
      (contractualDeletionRules futurePromise ++ [contractualNoticeEntryRule futurePromise actualNotice (happened 4 4)]),
    demo "1179-FUTURE-CONDITIONAL-GRANT-CLAIM"
      "Ein künftiger und bedingter Anspruch betrifft die rechtlich belegte Einräumung der nachrangigen Dienstbarkeit."
      (contractualDeletionRules { futurePromise with
        interestAtProposedEntry := .rightOrOwnershipClaim { promiseOfTransfer with object := .grantOfQualifyingRight easement } }),
    demo "1179-ENTRY-DATE-MISMATCH"
      "Die Eignung des Anspruchs ist belegt. Die benannte Eintragung stimmt zeitlich nicht mit dem für sie geprüften Registerbeleg überein."
      [contractualNoticeEntryRule futurePromise actualNotice (happened 4 5)],
    demo "1179a-UNION-LATER-THAN-REGISTRATION"
      "Die Hypothek des Gläubigers ist seit 10. März eingetragen. Eine vorrangige Hypothek vereinigt sich ab 2. April mit dem Eigentum."
      (statutoryDeletionRules deletion false),
    demo "1179a-UNION-ALREADY-AT-REGISTRATION"
      "Die vorrangige Hypothek ist bereits beim Eintrag der begünstigten Hypothek mit dem Eigentum vereinigt."
      (statutoryDeletionRules { deletion with event := { union with joined := happened 2 20 } } false),
    demo "1179a-UNION-ENDED-BEFORE-REGISTRATION"
      "Die historische Vereinigung ist bereits vor Eintritt des maßgeblichen Eintragungsereignisses beendet."
      (statutoryDeletionRules { deletion with event := { union with joined := happened 2 20, history := .ended (happened 3 7) .yes } } false),
    demo "1179a-EQUAL-RANK"
      "Breite und zeitliche Zuordnung sind geprüft. Die betroffene Hypothek steht im einschlägigen Zeitpunkt im gleichen Rang."
      (statutoryDeletionRules { deletion with targetRelativeToBenefiting := .equal } false),
    demo "1179a-JUNIOR-RANK"
      "Die im Übrigen konkret bezeichnete Zielhypothek steht im Nachrang."
      (statutoryDeletionRules { deletion with targetRelativeToBenefiting := .junior } false),
    demo "1179a-REGISTRATION-ANCHOR-OPEN"
      "Die rechtlich maßgebliche Eintragung ist noch nicht sicher zeitlich zugeordnet."
      (statutoryDeletionRules { deletion with anchor := .unknown } false),
    demo "1179a-FORMER-OWNER-PERIOD"
      "Eine Vereinigung fällt in Adas Eigentümerperiode. Später geht das Eigentum durch Sondernachfolge auf Bea über."
      (statutoryDeletionRules oldOwnerClaim false),
    demo "1179a-LATER-OWNER-DOES-NOT-ADOPT-EARLIER-UNION"
      "Bea tritt erst nach Ende der festgestellten Vereinigung im Eigentum nach."
      (statutoryDeletionRules newOwnerOldUnion false),
    demo "1179a-LATER-OWNER-AND-OWN-UNION"
      "Nach Sondernachfolge tritt die Vereinigung der zugeordneten Rechtspositionen in Beas eigener Eigentumsphase ein."
      (statutoryDeletionRules newOwnerTheirUnion false),
    demo "1179a-NEVER-ARISING-CLAIM-BECOMES-DEFINITE"
      "Die Vereinigung nach § 1163 Absatz 1 Satz 1 ist am 20. April beendet. Erst am 25. Mai ist das endgültige Ausbleiben der Forderung rechtlich festgestellt."
      (statutoryDeletionRules afterDefinitiveAppears false),
    demo "1179a-NEVER-ARISING-CLAIM-NOT-YET-DEFINITE"
      "Bei der früheren Vereinigung ist noch nicht rechtlich festgestellt, ob die zu sichernde Forderung künftig entstehen wird."
      (statutoryDeletionRules neverDefinitive false),
    demo "1179a-BEFORE-LETTER-DELIVERY"
      "Die Hypothek steht dem Eigentümer allein nach § 1163 Absatz 2 vor der maßgeblichen Briefübergabe zu."
      (statutoryDeletionRules waitingForPaper false),
    demo "1179a-REGISTERED-SUCCESSOR-STANDING"
      "Die begünstigte Hypothek fällt unter § 1163. Die Eigentümerperson und ihr Rechtsnachfolger sind nicht für diese Hypothek eingetragen. Die vorliegende Person ist Rechtsnachfolgerin der eingetragenen Gläubigerin."
      (statutoryDeletionRules registered1163 false),
    demo "1179a-REGISTRY-OF-OWNER-INVOLVED"
      "Für die begünstigte Hypothek ist die Eigentümerin im Buch eingetragen. Die allein auf § 1179a Absatz 3 gestützte Gläubigerlegitimation greift hier nicht."
      (statutoryDeletionRules { registered1163 with
        claimant := .registerBased1163 (claimantOf beneficiary owner "Nachfolgerin") .yes .no } false),
    demo "1179a-LATER-RANK-CHANGE-SETS-ANCHOR"
      "Die begünstigte Hypothek tritt nach § 880 zurück. Der tatsächliche Rangänderungseintrag wirkt ab 10. April und bestimmt den gehobenen Rang der Zielhypothek."
      (statutoryDeletionRules newlyJunior false),
    demo "1179a-WRONG-RANK-CHANGE-ENTRY-TIME"
      "Der als maßgeblich angegebene Zeitpunkt stimmt mit dem tatsächlich zugeordneten Rangänderungseintrag nicht überein."
      (statutoryDeletionRules { newlyJunior with anchor := .newRankEntry recordedRankChange (happened 4 11) .yes } false),
    demo "1179a-PARTIAL-EXCLUSION-VALIDLY-REGISTERED"
      "Der bestimmte Ausschluss gehört zum Inhalt der begünstigten Hypothek und ist mit Bezug auf die Bezeichnung in der Eintragungsbewilligung eingetragen."
      (registeredExclusionRules deletion block ++ statutoryDeletionRules { deletion with exclusion := .enteredClause block } false),
    demo "1179a-EXCLUSION-DOES-NOT-COVER-THIS-UNION"
      "Der eingetragene Ausschluss betrifft nach seiner rechtlich geprüften Reichweite einen anderen Vereinigungsfall."
      (statutoryDeletionRules uncoveredUnion false),
    demo "1179a-LIFTING-DOES-NOT-REVIVE-OLD-CLAIM"
      "Die erfasste Vereinigung endet am 20. April vor der Aufhebung des eingetragenen Ausschlusses am 1. Mai."
      (statutoryDeletionRules oldUnionAfterLift false),
    demo "1179a-LIFTING-DURING-CONTINUING-UNION"
      "Die Vereinigung besteht bei Aufhebung des einschlägigen Ausschlusses am 1. Mai fort."
      (statutoryDeletionRules continuingUnionAfterLift false),
    demo "1179a-UNION-FIRST-BEGINS-AFTER-LIFT"
      "Die erste Vereinigung tritt am 20. Mai nach Aufhebung des Ausschlusses ein."
      (statutoryDeletionRules firstUnionAfterLift false),
    demo "1179b-REGISTERED-CLAIMANT"
      "Der nachgewiesen eingetragene Gläubiger verlangt Löschung seiner eigenen Hypothek wegen Vereinigung mit dem Eigentum."
      (statutoryDeletionRules sameRight true),
    demo "1179b-LETTER-QUALIFIED-CLAIMANT"
      "Der Briefinhaber ist für genau diese Hypothek durch eine vom eingetragenen Gläubiger ausgehende zusammenhängende Urkundenreihe nach § 1155 ausgewiesen."
      (statutoryDeletionRules briefHolder true),
    demo "1179b-LETTER-CHAIN-INCOMPLETE"
      "Der Briefinhaber hat noch keine vollständige Urkundenreihe nachgewiesen."
      (statutoryDeletionRules { briefHolder with claimant := .ownMortgageLetter { genuineChain with decisiveChainReviewed := .no } } true),
    demo "1179b-CORRESPONDING-BEFORE-LETTER"
      "Beim eigenen Hypothekenrecht beruht die Vereinigung auf § 1163 Absatz 2. Der gesetzlich bezeichnete Ausschluss des Anspruchs wird entsprechend angewandt."
      (statutoryDeletionRules { sameRight with event := waitingForPaper.event } true),
    demo "1179b-CORRESPONDING-EXCLUSION-SCOPE"
      "Für die eigene Hypothek wird ein rechtlich wirksamer eingetragener Ausschluss geprüft, der diesen Vereinigungsfall erfasst."
      (statutoryDeletionRules { sameRight with exclusion := .enteredClause { block with beneficiaryMortgage := target.id } } true),
    demo "1179b-REGISTER-SUCCESSOR-ALONE-INSUFFICIENT"
      "Die Person ist bisher lediglich als Rechtsnachfolgerin der eingetragenen Gläubigerin nachgewiesen. Der Briefpfad ist nicht geltend gemacht."
      (statutoryDeletionRules { sameRight with claimant := registered1163.claimant } true)
  ]

end GermanLegalLean.BGB.MortgageArrearsAndDeletion
