import GermanLegalLean.Statutes.BGB.PerformanceBreach

namespace GermanLegalLean.BGB.LandRegisterTransactions

open PerformanceBreach (Occurrence Record)

def agreementSource := "bgb.873.1.1.agreement-and-registration"
def notarialBindingSource := "bgb.873.2.1.notarial-binding"
def officeBindingSource := "bgb.873.2.1.registry-declarations"
def filingBindingSource := "bgb.873.2.1.filed-declarations"
def authorizationBindingSource := "bgb.873.2.1.handed-authorization"
def incorporateSource := "bgb.874.1.incorporate-authorization"
def previousEntrySource := "bgb.874.2.previous-entry-equivalence"
def releaseSource := "bgb.875.1.1.release-and-deletion"
def releaseRecipientSource := "bgb.875.1.2.release-recipient"
def releaseOfficeBindingSource := "bgb.875.2.1.registry-binding"
def releaseAuthorizationBindingSource := "bgb.875.2.1.handed-deletion-authorization"
def directBurdenSource := "bgb.876.1.direct-burden-consent"
def dominantBurdenSource := "bgb.876.2.dominant-parcel-consent"
def unaffectedSource := "bgb.876.2.unaffected-right-exception"
def consentRecipientSource := "bgb.876.3.consent-recipient"
def irrevocableSource := "bgb.876.3.consent-irrevocability"
def contentSource := "bgb.877.1.content-change-reference"
def restrictionSource := "bgb.878.1.later-disposition-restriction"

private def finding (id : String) (sources : List String) (subject outcome : String)
    (guard : Guard) (eventAt : Option Tick := none) : Branch String :=
  ⟨id, sources, subject, outcome, guard, eventAt⟩

structure Matter where
  id : String
  parcel : String
  holder : String
  other : String
  registry : String
  registryCompetent : Evidence := .unknown
  asOf : Tick
  deriving Repr

def Matter.identified (m : Matter) : Guard := .all [
  .check "Rechtsvorgang, betroffenes Grundstück und beteiligte Personen sind bezeichnet"
    (!m.id.isEmpty && !m.parcel.isEmpty && !m.holder.isEmpty && !m.other.isEmpty),
  .check "Grundbuchamt ist konkret bezeichnet" !m.registry.isEmpty,
  .fact "Bezeichnetes Grundbuchamt ist für das Grundstück zuständig" m.registryCompetent]

inductive Operation where
  | transferOwnership
  | burdenLand (right : String)
  | transferRight (right : String)
  | burdenRight (right : String)
  | changeContent (right : String)
  | changeRank (yielding advancing : String)
  deriving BEq, Repr

def Operation.section873 : Operation → Bool
  | .changeContent _ | .changeRank _ _ => false
  | _ => true

def Operation.section877 : Operation → Bool
  | .changeContent _ => true
  | _ => false

def Operation.isRankChange : Operation → Bool
  | .changeRank _ _ => true
  | _ => false

def Operation.rightIdentified : Operation → Bool
  | .transferOwnership => true
  | .burdenLand right | .transferRight right | .burdenRight right | .changeContent right => !right.isEmpty
  | .changeRank lower higher => !lower.isEmpty && !higher.isEmpty && lower != higher

inductive RegisterAction where
  | entry | deletion
  deriving BEq, Repr

structure RegisterRecord where
  observation : Occurrence
  matter : String
  registry : String
  action : RegisterAction
  matchesIntendedChange : Evidence := .unknown
  deriving Repr

def RegisterRecord.guard (entry : RegisterRecord) (m : Matter) (action : RegisterAction)
    (asOf : Tick) (source : String) : Guard := .all [
  entry.observation.observed asOf "Eintragung oder Löschung im Grundbuch" [source],
  .check "Dokumentierter Grundbuchvorgang betrifft dieselbe Rechtsänderung im zuständigen Amt"
    (entry.matter == m.id && entry.registry == m.registry && entry.action == action),
  .fact "Grundbuchvorgang entspricht inhaltlich der konkret geprüften Verfügung"
    entry.matchesIntendedChange [source]]

def matchingRegisterRecord (entry : Record RegisterRecord) (m : Matter) (action : RegisterAction)
    (asOf : Tick) (source : String) : Guard :=
  entry.guard "Einschlägiger Grundbuchvorgang" [source] (fun e => e.guard m action asOf source)

structure AgreementDeclaration where
  observation : Occurrence
  matter : String
  operation : Operation
  holder : String
  other : String
  mutualAgreement : Evidence := .unknown
  holderEntitledAtDeclaration : Evidence := .unknown
  deriving Repr

inductive BindingForm where
  | notarized | declaredBeforeRegistry | submittedToRegistry | entryAuthorization
  deriving BEq, Repr

def BindingForm.source : BindingForm → String
  | .notarized => notarialBindingSource
  | .declaredBeforeRegistry => officeBindingSource
  | .submittedToRegistry => filingBindingSource
  | .entryAuthorization => authorizationBindingSource

def BindingForm.label : BindingForm → String
  | .notarized => "notarielle Beurkundung der Erklärungen"
  | .declaredBeforeRegistry => "Abgabe der Erklärungen vor dem Grundbuchamt"
  | .submittedToRegistry => "Einreichung der Erklärungen beim Grundbuchamt"
  | .entryAuthorization => "Überlassung der GBO-gemäßen Eintragungsbewilligung"

structure AgreementForm where
  observation : Occurrence
  matter : String
  mode : BindingForm
  registry : String := ""
  giver : String := ""
  recipient : String := ""
  legalFormVerified : Evidence := .unknown
  deriving Repr

structure AgreementFacts where
  matter : Matter
  operation : Operation
  agreement : Record AgreementDeclaration := {}
  registration : Record RegisterRecord := {}
  formEvidence : List AgreementForm := []
  formsComplete : Evidence := .unknown
  statuteOtherwiseProvides : Evidence := .unknown
  agreementContinuingAtCompletion : Evidence := .unknown
  deriving Repr

def AgreementFacts.scope (f : AgreementFacts) : Guard := .all [f.matter.identified,
  .check "Berechtigter und anderer Teil bei der Einigung sind verschieden" (f.matter.holder != f.matter.other),
  .check "Bezeichneter Vorgang nach § 873 oder § 877 ist eine Einigung über die identifizierte Rechtsänderung"
    ((f.operation.section873 || f.operation.section877) && f.operation.rightIdentified),
  .deny (.fact "Gesetz bestimmt für gerade diese Rechtsänderung etwas anderes"
    f.statuteOtherwiseProvides [agreementSource])]

private def occurrenceBy (event : Occurrence) (time : Tick) (earlier : Bool)
    (label : String) (sources : List String) : Guard := .all [
  event.observed time label sources,
  if earlier then .check s!"Belegtes Ereignis bei t={event.atTime} liegt strikt vor t={time}" (event.atTime < time)
  else .top]

def AgreementFacts.agreementAt (f : AgreementFacts) (time : Tick) (earlier : Bool := false) : Guard :=
  f.agreement.guard "Dingliche Einigung über die konkrete Rechtsänderung" [agreementSource] fun a => .all [
    occurrenceBy a.observation time earlier "Erklärung beider Beteiligter" [agreementSource],
    .check "Einigung betrifft diese Rechtsänderung zwischen den bezeichneten Personen"
      (a.matter == f.matter.id && a.operation == f.operation && a.holder == f.matter.holder && a.other == f.matter.other),
    .fact "Wirksame dingliche Einigung über den bestimmten Inhalt" a.mutualAgreement [agreementSource],
    .fact "Erklärung stammt von dem für diese Verfügung Berechtigten"
      a.holderEntitledAtDeclaration [agreementSource]]

def AgreementFacts.registeredAt (f : AgreementFacts) (time : Tick) : Guard :=
  matchingRegisterRecord f.registration f.matter .entry time agreementSource

def concurrenceRule (f : AgreementFacts) : Branch String :=
  let time := do
    let a ← f.agreement.selected
    let entry ← f.registration.selected
    pure (max a.observation.atTime entry.observation.atTime)
  finding "land-register-concurrence" (if f.operation.section877 then [agreementSource, contentSource]
      else [agreementSource]) f.matter.id
    "Die Einigungs- und Eintragungsvoraussetzungen für die bezeichnete dingliche Rechtsänderung sind belegt."
    (.all [f.scope, f.agreementAt f.matter.asOf, f.registeredAt f.matter.asOf,
      .fact "Die Einigung gilt im Zeitpunkt des letzten für die Rechtsänderung erforderlichen Ereignisses fort"
        f.agreementContinuingAtCompletion [agreementSource]]) time

def AgreementForm.attested (cert : AgreementForm) (m : Matter) (time : Tick) (earlier : Bool) : Guard :=
  let source := cert.mode.source
  let roles := match cert.mode with
    | .notarized => Guard.top
    | .declaredBeforeRegistry | .submittedToRegistry =>
      .check "Der Formnachweis betrifft das zuständige Grundbuchamt" (cert.registry == m.registry)
    | .entryAuthorization => .check "Berechtigter überließ die Eintragungsbewilligung gerade dem anderen Teil"
        (cert.giver == m.holder && cert.recipient == m.other)
  .all [occurrenceBy cert.observation time earlier cert.mode.label [source],
    .check "Formnachweis bezieht sich auf genau die ausgewählte dingliche Einigung" (cert.matter == m.id),
    roles,
    .fact "Die bezeichnete Form erfasst die erforderlichen Erklärungen oder die GBO-gemäße Bewilligung"
      cert.legalFormVerified [source]]

private def omitted (complete : Evidence) (label : String) (sources : List String) : Guard :=
  .fact (label ++ " in einem weiteren einschlägigen Beleg") (absentEvidence complete) sources

def agreementBindingAt (f : AgreementFacts) (time : Tick) (earlier : Bool := false) : Guard := .all [
  f.scope, f.agreementAt time earlier,
  .any (omitted f.formsComplete "Bindungsgrund" [notarialBindingSource, officeBindingSource,
    filingBindingSource, authorizationBindingSource] :: f.formEvidence.map (fun cert => cert.attested f.matter time earlier))]

def agreementBindingRule (f : AgreementFacts) (mode : BindingForm) : Branch String :=
  let time := f.matter.asOf
  let acceptable := f.formEvidence.filter (·.mode == mode)
  let sources := if f.operation.section877 then [mode.source, contentSource] else [mode.source]
  finding s!"land-binding-{reprStr mode}" sources f.matter.id
    s!"Bindung an die dingliche Einigung wurde vor Eintragung begründet durch {mode.label}."
    (.all [f.scope, f.agreementAt time, .deny (f.registeredAt time),
      .any (omitted f.formsComplete mode.label [mode.source] ::
        acceptable.map (fun cert => cert.attested f.matter time false))])

inductive Recipient where
  | registry (office : String)
  | beneficiary (person : String)
  | other | unknown | disputed
  deriving Repr

def Recipient.allowed (recipient : Recipient) (m : Matter) (source : String)
    (beneficiary : Option String := some m.other) : Guard :=
  match recipient with
  | .registry office => .check "Erklärung gegenüber dem zuständigen Grundbuchamt" (office == m.registry)
  | .beneficiary person => match beneficiary with
      | some expected => .check "Erklärung gegenüber der konkret begünstigten Person" (!expected.isEmpty && person == expected)
      | none => .fact "Durch die geprüfte Erklärung begünstigte Person" .unknown [source]
  | .other => .fact "Erklärung gegenüber gesetzlich zulässigem Empfänger" .no [source]
  | .unknown => .fact "Empfänger der rechtlich maßgeblichen Erklärung" .unknown [source]
  | .disputed => .fact "Empfänger der rechtlich maßgeblichen Erklärung" .disputed [source]

structure ReleaseDeclaration where
  observation : Occurrence
  matter : String
  right : String
  declarant : String
  recipient : Recipient
  holderEntitled : Evidence := .unknown
  effectiveRelease : Evidence := .unknown
  deriving Repr

structure DeletionPermission where
  observation : Occurrence
  matter : String
  right : String
  giver : String
  recipient : String
  compliesWithGBO : Evidence := .unknown
  deriving Repr

structure ReleaseFacts where
  matter : Matter
  right : String
  declaration : Record ReleaseDeclaration := {}
  deletion : Record RegisterRecord := {}
  permission : Record DeletionPermission := {}
  statuteOtherwiseProvides : Evidence := .unknown
  declarationContinuingAtCompletion : Evidence := .unknown
  deriving Repr

def ReleaseFacts.scope (f : ReleaseFacts) : Guard := .all [f.matter.identified,
  .check "Aufzuhebendes Recht am Grundstück ist bezeichnet" !f.right.isEmpty,
  .deny (.fact "Das Gesetz ordnet für diese Aufhebung ein anderes Vorgehen an"
    f.statuteOtherwiseProvides [releaseSource])]

def ReleaseDeclaration.guard (d : ReleaseDeclaration) (f : ReleaseFacts) (time : Tick)
    (earlier : Bool := false) : Guard := .all [
  occurrenceBy d.observation time earlier "Aufgabeerklärung wirksam abgegeben" [releaseSource, releaseRecipientSource],
  .check "Aufgabeerklärung betrifft das bezeichnete Recht, den Vorgang und den Berechtigten"
    (d.matter == f.matter.id && d.right == f.right && d.declarant == f.matter.holder),
  .fact "Aufgebender war für das Recht Berechtigter" d.holderEntitled [releaseSource],
  d.recipient.allowed f.matter releaseRecipientSource,
  .fact "Aufgabe des bezeichneten Rechts ist rechtswirksam erklärt" d.effectiveRelease [releaseSource]]

def ReleaseFacts.declaredAt (f : ReleaseFacts) (time : Tick) (earlier : Bool := false) : Guard :=
  f.declaration.guard "Aufgabeerklärung des Berechtigten" [releaseSource, releaseRecipientSource]
    (fun d => d.guard f time earlier)

def ReleaseFacts.deletedAt (f : ReleaseFacts) (time : Tick) : Guard :=
  matchingRegisterRecord f.deletion f.matter .deletion time releaseSource

def ReleaseFacts.completion (f : ReleaseFacts) : Option Tick := do
  let declaration ← f.declaration.selected
  let deletion ← f.deletion.selected
  return max declaration.observation.atTime deletion.observation.atTime

def releaseRule (f : ReleaseFacts) : Branch String :=
  finding "land-release-concurrence" [releaseSource, releaseRecipientSource] f.matter.id
    "Die passende Aufgabeerklärung des Berechtigten und die Löschung des Rechts sind nach § 875 Abs. 1 belegt."
    (.all [f.scope, f.declaredAt f.matter.asOf, f.deletedAt f.matter.asOf,
      .fact "Aufgabeerklärung gilt beim letzten für die Aufhebung erforderlichen Ereignis fort"
        f.declarationContinuingAtCompletion [releaseSource]]) f.completion

def releaseToRegistry (f : ReleaseFacts) (time : Tick) (earlier : Bool) : Guard :=
  f.declaration.guard "Aufgabeerklärung gegenüber dem Grundbuchamt" [releaseOfficeBindingSource] fun d => .all [
    d.guard f time earlier,
    (match d.recipient with
    | .registry office => .check "Erklärung dem zuständigen Grundbuchamt gegenüber abgegeben" (office == f.matter.registry)
    | .unknown => .fact "Empfangszuständiges Grundbuchamt als Adressat" .unknown [releaseOfficeBindingSource]
    | .disputed => .fact "Empfangszuständiges Grundbuchamt als Adressat" .disputed [releaseOfficeBindingSource]
    | _ => .bottom)]

def handedDeletionPermission (f : ReleaseFacts) (time : Tick) (earlier : Bool) : Guard := .all [
  f.declaredAt time earlier,
  f.permission.guard "Dem Begünstigten überlassene Löschungsbewilligung" [releaseAuthorizationBindingSource] fun p => .all [
    occurrenceBy p.observation time earlier "Überlassung der Löschungsbewilligung" [releaseAuthorizationBindingSource],
    .check "Berechtigter überließ dem Begünstigten die Bewilligung gerade für diesen Vorgang und dieses Recht"
      (p.matter == f.matter.id && p.right == f.right && p.giver == f.matter.holder && p.recipient == f.matter.other),
    .fact "Löschungsbewilligung entspricht den Vorschriften der Grundbuchordnung"
      p.compliesWithGBO [releaseAuthorizationBindingSource]]]

def releaseBindingAt (f : ReleaseFacts) (time : Tick) (earlier : Bool := false) : Guard := .all [
  f.scope, .any [releaseToRegistry f time earlier, handedDeletionPermission f time earlier]]

def releaseOfficeBindingRule (f : ReleaseFacts) : Branch String :=
  finding "land-release-office-binding" [releaseOfficeBindingSource] f.matter.id
    "Der Berechtigte ist vor der Löschung an die dem Grundbuchamt gegenüber abgegebene Erklärung gebunden."
    (.all [f.scope, releaseToRegistry f f.matter.asOf false, .deny (f.deletedAt f.matter.asOf)])

def releasePermissionBindingRule (f : ReleaseFacts) : Branch String :=
  finding "land-release-authorization-binding" [releaseAuthorizationBindingSource] f.matter.id
    "Die dem Begünstigten überlassene GBO-gemäße Löschungsbewilligung begründet die Bindung vor der Löschung."
    (.all [f.scope, handedDeletionPermission f f.matter.asOf false, .deny (f.deletedAt f.matter.asOf)])

inductive IncorporationKind where
  | registrationAuthorization | previouslyRegistered | otherwise | unknown | disputed
  deriving BEq, Repr

structure IncorporationFacts where
  matter : Matter
  operation : Operation
  entry : Record RegisterRecord := {}
  medium : IncorporationKind := .unknown
  recordedReference : Evidence := .unknown
  describesContentOnly : Evidence := .unknown
  statuteOtherwiseProvides : Evidence := .unknown
  matchesGBO44 : Evidence := .unknown
  deriving Repr

def incorporationScope (f : IncorporationFacts) : Guard := .all [f.matter.identified,
  .check "Eintragung betrifft die Grundstücksbelastung oder eine Änderung des Rechtsinhalts"
    ((match f.operation with | .burdenLand _ | .changeContent _ => true | _ => false) && f.operation.rightIdentified),
  matchingRegisterRecord f.entry f.matter .entry f.matter.asOf incorporateSource,
  .fact "Bezugnahme ist in der konkreten Eintragung enthalten" f.recordedReference [incorporateSource],
  .fact "Bezugnahme dient der näheren Bezeichnung des Rechtsinhalts" f.describesContentOnly [incorporateSource],
  .deny (.fact "Das Gesetz verlangt für diese Angaben eine andere Bezeichnung"
    f.statuteOtherwiseProvides [incorporateSource])]

def incorporationTest (medium expected : IncorporationKind) (source : String) : Guard :=
  .fact "Die bezeichnete Bezugnahmeart liegt vor" (match medium with
    | .unknown => .unknown | .disputed => .disputed
    | actual => if actual == expected then .yes else .no) [source]

def incorporationRule (f : IncorporationFacts) : Branch String :=
  finding "land-incorporate-authorization" [incorporateSource] f.matter.id
    "Die eingetragene Bezugnahme auf die Eintragungsbewilligung kann den Rechtsinhalt näher bezeichnen."
    (.all [incorporationScope f, incorporationTest f.medium .registrationAuthorization incorporateSource])

def previousEntryRule (f : IncorporationFacts) : Branch String :=
  finding "land-incorporate-previous-entry" [previousEntrySource, incorporateSource] f.matter.id
    "Die Bezugnahme auf die bisherige Eintragung steht der Bezugnahme auf die Bewilligung gleich."
    (.all [incorporationScope f, incorporationTest f.medium .previouslyRegistered previousEntrySource,
      .fact "Bezugnahme auf die bisherige Eintragung entspricht § 44 Abs. 3 Satz 2 GBO"
        f.matchesGBO44 [previousEntrySource]])

def contentChangeRule (f : AgreementFacts) : Branch String :=
  finding "land-content-change" [contentSource] f.matter.id
    "Auf diese Änderung des Rechtsinhalts sind die §§ 873, 874 und 876 anzuwenden."
    (.all [f.matter.identified,
      .check "Vorgang ändert den Inhalt eines konkret bezeichneten Rechts"
        (f.operation.section877 && f.operation.rightIdentified)])

def rankChangeScopeRule (f : AgreementFacts) : Branch String :=
  finding "land-rank-distinct" [contentSource] f.matter.id
    "Der bezeichnete Rangwechsel ist eine gesondert nach der Rangregelung des § 880 zu prüfende Rechtsfrage."
    (.all [f.matter.identified,
      .check "Vorgang betrifft ausschließlich den Rang zweier konkret bezeichneter Rechte"
        (f.operation.isRankChange && f.operation.rightIdentified)])

inductive AffectedDisposition where
  | release (facts : ReleaseFacts)
  | contentChange (facts : AgreementFacts)
  deriving Repr

def AffectedDisposition.matter : AffectedDisposition → Matter
  | .release facts => facts.matter
  | .contentChange facts => facts.matter

def AffectedDisposition.scope : AffectedDisposition → Guard
  | .release facts => facts.scope
  | .contentChange facts => .all [facts.matter.identified,
      .check "Änderung eines Rechtsinhalts im Rahmen des § 877"
        (facts.operation.section877 && facts.operation.rightIdentified)]

inductive BurdenPosition where
  | directlyOnRight
  | onDominantParcel (parcel : String)
  deriving Repr

def BurdenPosition.source : BurdenPosition → String
  | .directlyOnRight => directBurdenSource
  | .onDominantParcel _ => dominantBurdenSource

structure ThirdPartyDeclaration where
  observation : Occurrence
  matter : String
  thirdRight : String
  declarant : String
  recipient : Recipient
  effectiveConsent : Evidence := .unknown
  deriving Repr

structure ThirdBurden where
  right : String
  holder : String
  position : BurdenPosition
  burdenExistsForThisDisposition : Evidence := .unknown
  benefitedOwnerOfOtherParcel : Evidence := .unknown
  thirdRightAffected : Evidence := .unknown
  consentBeneficiary : Option String := none
  consent : Record ThirdPartyDeclaration := {}
  deriving Repr

def burdenScope (d : AffectedDisposition) (b : ThirdBurden) : Guard :=
  let m := d.matter
  let source := b.position.source
  let mapped := match b.position with
    | .directlyOnRight => Guard.top
    | .onDominantParcel parcel => .all [
        .check "Mit dem Drittrecht belastetes herrschendes Grundstück ist ein anderes Grundstück"
          (!parcel.isEmpty && parcel != m.parcel),
        .fact "Das geprüfte Recht steht dem jeweiligen Eigentümer dieses anderen Grundstücks zu"
          b.benefitedOwnerOfOtherParcel [source]]
  .all [d.scope, .check "Drittrecht und davon betroffener Dritter sind konkret bezeichnet"
    (!b.right.isEmpty && !b.holder.isEmpty && b.holder != m.holder),
    .fact "Die bezeichnete Belastung mit dem Drittrecht besteht für diesen Vorgang"
      b.burdenExistsForThisDisposition [source], mapped]

def requiresThirdPartyConsent (d : AffectedDisposition) (b : ThirdBurden) : Guard :=
  let needs := match b.position with
    | .directlyOnRight => Guard.top
    | .onDominantParcel _ => .fact "Das Recht des Dritten wird durch diesen Vorgang berührt"
        b.thirdRightAffected [dominantBurdenSource, unaffectedSource]
  .all [burdenScope d b, needs]

def requiredConsentRule (d : AffectedDisposition) (b : ThirdBurden) : Branch String :=
  finding "land-third-party-consent-required" [b.position.source] b.right
    s!"Die Zustimmung des Dritten {b.holder} ist für den geprüften Vorgang erforderlich."
    (requiresThirdPartyConsent d b)

def unaffectedRightRule (d : AffectedDisposition) (b : ThirdBurden) : Branch String :=
  let dominant := match b.position with | .onDominantParcel _ => true | _ => false
  finding "land-dominant-parcel-right-unaffected" [dominantBurdenSource, unaffectedSource] b.right
    "Für das durch den Vorgang unberührte Drittrecht am anderen Grundstück ist die Zustimmung nach § 876 Satz 2 entbehrlich."
    (.all [burdenScope d b, .check "Belastung betrifft das andere Grundstück" dominant,
      .deny (.fact "Das Recht des Dritten ist berührt" b.thirdRightAffected [unaffectedSource])])

def thirdConsentAt (d : AffectedDisposition) (b : ThirdBurden) (time : Tick) : Guard :=
  let m := d.matter
  b.consent.guard "Zustimmung zur bezeichneten Verfügung" [consentRecipientSource] fun c => .all [
    c.observation.observed time "Zustimmung des Dritten" [consentRecipientSource],
    .check "Zustimmung betrifft diesen Vorgang und ist dem Inhaber des Drittrechts zugeordnet"
      (c.matter == m.id && c.thirdRight == b.right && c.declarant == b.holder),
    c.recipient.allowed m consentRecipientSource b.consentBeneficiary,
    .fact "Zustimmung ist für diesen Vorgang rechtswirksam erklärt" c.effectiveConsent [consentRecipientSource]]

def consentRecipientRule (d : AffectedDisposition) (b : ThirdBurden) : Branch String :=
  finding "land-third-consent-recipient" [consentRecipientSource] b.right
    "Die erforderliche Zustimmung des Dritten ist gegenüber dem rechtlich vorgesehenen Empfänger erklärt."
    (.all [requiresThirdPartyConsent d b, thirdConsentAt d b d.matter.asOf])

def irrevocableConsentRule (d : AffectedDisposition) (b : ThirdBurden) : Branch String :=
  finding "land-third-consent-irrevocable" [irrevocableSource] b.right
    "Die nach § 876 erklärte Zustimmung des Dritten ist unwiderruflich."
    (.all [requiresThirdPartyConsent d b, thirdConsentAt d b d.matter.asOf])

structure BurdensAssessment where
  identified : List ThirdBurden := []
  allRelevantIdentified : Evidence := .unknown
  deriving Repr

def BurdensAssessment.clearedAt (burdens : BurdensAssessment) (d : AffectedDisposition) (time : Tick) : Guard :=
  .all (.deny (.fact "Eine weitere relevante Drittbelastung steht ohne geprüfte Zustimmung im Raum"
      (absentEvidence burdens.allRelevantIdentified) [directBurdenSource, dominantBurdenSource]) ::
    burdens.identified.map fun b => .any [.deny (requiresThirdPartyConsent d b), thirdConsentAt d b time])

def releaseWithThirdRightsRule (f : ReleaseFacts) (burdens : BurdensAssessment) : Branch String :=
  let d := AffectedDisposition.release f
  let clearance := match f.completion with
    | some time => burdens.clearedAt d time
    | none => .fact "Zeitpunkt für die Prüfung der bis dahin erklärten Zustimmungen" .unknown [consentRecipientSource]
  finding "land-release-third-rights" [releaseSource, directBurdenSource, dominantBurdenSource]
    f.matter.id "Die Voraussetzungen der §§ 875 und 876 sind im geprüften Ausschnitt gemeinsam belegt."
    (.all [(releaseRule f).guard, clearance]) f.completion

def contentChangeWithThirdRightsRule (f : AgreementFacts) (burdens : BurdensAssessment) : Branch String :=
  let d := AffectedDisposition.contentChange f
  let completed := concurrenceRule f
  let clearance := match completed.eventAt with
    | some time => burdens.clearedAt d time
    | none => .fact "Zeitpunkt für die Prüfung der bis dahin erklärten Zustimmungen" .unknown [consentRecipientSource]
  finding "land-content-change-third-rights" [contentSource, agreementSource, directBurdenSource, dominantBurdenSource]
    f.matter.id "Für die Änderung des Rechtsinhalts sind Einigung, Eintragung und geprüfte Drittzustimmungen belegt."
    (.all [(contentChangeRule f).guard, completed.guard, clearance]) completed.eventAt

inductive ProtectedDeclaration where
  | bilateral (facts : AgreementFacts)
  | relinquishment (facts : ReleaseFacts)
  deriving Repr

def ProtectedDeclaration.matter : ProtectedDeclaration → Matter
  | .bilateral f => f.matter
  | .relinquishment f => f.matter

def ProtectedDeclaration.requestedAction : ProtectedDeclaration → RegisterAction
  | .bilateral _ => .entry
  | .relinquishment _ => .deletion

def ProtectedDeclaration.bindingStrictlyBefore (decl : ProtectedDeclaration) (time : Tick) : Guard :=
  match decl with
  | .bilateral facts => agreementBindingAt facts time true
  | .relinquishment facts => releaseBindingAt facts time true

structure RegisterApplication where
  observation : Occurrence
  matter : String
  registry : String
  action : RegisterAction
  effectiveApplication : Evidence := .unknown
  deriving Repr

def RegisterApplication.strictlyBefore (app : RegisterApplication) (decl : ProtectedDeclaration)
    (time : Tick) : Guard :=
  let m := decl.matter
  .all [occurrenceBy app.observation time true "Antrag beim Grundbuchamt gestellt" [restrictionSource],
    .check "Antrag betrifft die konkrete Rechtsänderung im zuständigen Grundbuchamt"
      (app.matter == m.id && app.registry == m.registry && app.action == decl.requestedAction),
    .fact "Eintragungs- oder Löschungsantrag ist nach dem maßgeblichen Verfahrensrecht gestellt"
      app.effectiveApplication [restrictionSource]]

structure RestrictionEvent where
  observation : Occurrence
  matter : String
  restrictedPerson : String
  affectsThisDisposition : Evidence := .unknown
  deriving Repr

structure ProtectionFacts where
  declaration : ProtectedDeclaration
  application : Record RegisterApplication := {}
  restriction : Record RestrictionEvent := {}
  declarationCancelledBeforeRestriction : Evidence := .unknown
  deriving Repr

def dispositionProtectionGuard (f : ProtectionFacts) : Guard :=
  let m := f.declaration.matter
  f.restriction.guard "Einschlägige Verfügungsbeschränkung" [restrictionSource] fun r => .all [
    r.observation.observed m.asOf "Eintritt der Verfügungsbeschränkung" [restrictionSource],
    .check "Verfügungsbeschränkung trifft den bezeichneten Berechtigten in diesem Vorgang"
      (r.matter == m.id && r.restrictedPerson == m.holder),
    .fact "Die bezeichnete spätere Beschränkung erfasst gerade diese Verfügung"
      r.affectsThisDisposition [restrictionSource],
    f.declaration.bindingStrictlyBefore r.observation.atTime,
    .deny (.fact "Die Erklärung war vor der Beschränkung untergegangen"
      f.declarationCancelledBeforeRestriction [restrictionSource]),
    f.application.guard "Vor Eintritt der Beschränkung gestellter Antrag" [restrictionSource]
      (fun a => a.strictlyBefore f.declaration r.observation.atTime)]

def dispositionProtectionRule (f : ProtectionFacts) : Branch String :=
  finding "land-disposition-protection" [restrictionSource] f.declaration.matter.id
    "Die nach Bindung und Antrag eingetretene Beschränkung lässt diese Erklärung aus diesem Grund wirksam."
    (dispositionProtectionGuard f) (f.restriction.selected.map (·.observation.atTime))

private def matter : Matter := {
  id := "Grundbuchvorgang A"
  parcel := "Grundstück P"
  holder := "A"
  other := "B"
  registry := "Grundbuchamt G"
  registryCompetent := .yes
  asOf := 20
}

private def occurred (name : String) (time : Tick) : Occurrence := ⟨name, time, .yes⟩

private def closed (event : α) : Record α := ⟨some event, .yes⟩

private def absent : Record α := ⟨none, .yes⟩

private def agreementOf (operation : Operation) (time : Tick) : AgreementDeclaration :=
  ⟨occurred "Einigung" time, matter.id, operation, matter.holder, matter.other, .yes, .yes⟩

private def registered (action : RegisterAction) (time : Tick) : RegisterRecord :=
  ⟨occurred (match action with | .entry => "Eintragung" | .deletion => "Löschung") time,
    matter.id, matter.registry, action, .yes⟩

private def form (mode : BindingForm) (time : Tick) : AgreementForm :=
  ⟨occurred "Formereignis" time, matter.id, mode, matter.registry, matter.holder, matter.other, .yes⟩

private def agreementOnly (operation : Operation := .transferOwnership) : AgreementFacts := {
  matter, operation
  agreement := closed (agreementOf operation 10)
  registration := absent
  formsComplete := .yes
  statuteOtherwiseProvides := .no
  agreementContinuingAtCompletion := .yes
}

private def agreementCompleted (operation : Operation := .transferOwnership) : AgreementFacts :=
  { agreementOnly operation with registration := closed (registered .entry 15) }

private def notarial : AgreementFacts :=
  { agreementOnly .transferOwnership with formEvidence := [form .notarized 11] }

private def wrongAuthorization : AgreementFacts :=
  { agreementOnly .transferOwnership with formEvidence := [{ form .entryAuthorization 11 with recipient := "C" }] }

private def laterAgreement : AgreementFacts :=
  { agreementCompleted .transferOwnership with agreement := closed (agreementOf .transferOwnership 17) }

private def otherEntry : AgreementFacts :=
  { agreementCompleted .transferOwnership with
    registration := closed { registered .entry 15 with matter := "Ein anderer Grundbuchvorgang" } }

private def incorporation : IncorporationFacts := {
  matter
  operation := .burdenLand "Dienstbarkeit R"
  entry := closed (registered .entry 15)
  medium := .registrationAuthorization
  recordedReference := .yes
  describesContentOnly := .yes
  statuteOtherwiseProvides := .no
}

private def previousEntry : IncorporationFacts :=
  { incorporation with medium := .previouslyRegistered, matchesGBO44 := .yes }

private def releaseDeclaration (recipient : Recipient) : ReleaseDeclaration :=
  ⟨occurred "Aufgabeerklärung" 10, matter.id, "Dienstbarkeit R", matter.holder, recipient, .yes, .yes⟩

private def deletionAuthorization : DeletionPermission :=
  ⟨occurred "Überlassung der Löschungsbewilligung" 11, matter.id, "Dienstbarkeit R", matter.holder, matter.other, .yes⟩

private def releaseOnly (recipient : Recipient) : ReleaseFacts := {
  matter
  right := "Dienstbarkeit R"
  declaration := closed (releaseDeclaration recipient)
  deletion := absent
  permission := absent
  statuteOtherwiseProvides := .no
  declarationContinuingAtCompletion := .yes
}

private def toBeneficiary : ReleaseFacts := releaseOnly (.beneficiary matter.other)

private def toOffice : ReleaseFacts := releaseOnly (.registry matter.registry)

private def withPermission : ReleaseFacts := { toBeneficiary with permission := closed deletionAuthorization }

private def releaseCompleted : ReleaseFacts := { toBeneficiary with deletion := closed (registered .deletion 15) }

private def directBurden : ThirdBurden := {
  right := "Drittrecht T"
  holder := "C"
  position := .directlyOnRight
  burdenExistsForThisDisposition := .yes
  consentBeneficiary := some matter.other
  consent := absent
}

private def dominantBurden : ThirdBurden := {
  directBurden with
  position := .onDominantParcel "Grundstück Q"
  benefitedOwnerOfOtherParcel := .yes
  thirdRightAffected := .yes
}

private def consentOf (b : ThirdBurden) (recipient : Recipient) : ThirdBurden :=
  { b with consent := closed ⟨occurred "Zustimmung" 12, matter.id, b.right, b.holder, recipient, .yes⟩ }

private def change : AgreementFacts := agreementCompleted (.changeContent "Dienstbarkeit R")

private def rank : AgreementFacts := agreementCompleted (.changeRank "Dienstbarkeit R" "Drittrecht T")

private def protection (declaration : ProtectedDeclaration) (application restriction : Tick) : ProtectionFacts := {
  declaration
  application := closed ⟨occurred "Antrag" application, matter.id, matter.registry, declaration.requestedAction, .yes⟩
  restriction := closed ⟨occurred "Verfügungsbeschränkung" restriction, matter.id, matter.holder, .yes⟩
  declarationCancelledBeforeRestriction := .no
}

private def protectedTransfer : ProtectionFacts := protection (.bilateral notarial) 12 13

private def protectedRelease : ProtectionFacts := protection (.relinquishment toOffice) 12 13

private def protectedChange : ProtectionFacts :=
  protection (.bilateral { agreementOnly (.changeContent "Dienstbarkeit R") with
    formEvidence := [form .notarized 11] }) 12 13

private def protectionOtherFile : ProtectionFacts :=
  { protectedTransfer with application := closed ⟨occurred "Fremder Antrag" 12,
      "Ein anderer Grundbuchvorgang", matter.registry, .entry, .yes⟩ }

private def unresolved (branch : Branch String) : Bool :=
  !branch.guard.established && !branch.guard.established false

theorem concurrenceCases :
    (concurrenceRule (agreementCompleted .transferOwnership)).supported = true ∧
    (concurrenceRule (agreementCompleted (.burdenLand "Dienstbarkeit R"))).supported = true ∧
    (concurrenceRule (agreementCompleted (.transferRight "Dienstbarkeit R"))).supported = true ∧
    (concurrenceRule (agreementCompleted (.burdenRight "Dienstbarkeit R"))).supported = true ∧
    (concurrenceRule (agreementOnly .transferOwnership)).guard.established false = true ∧
    (concurrenceRule { agreementCompleted .transferOwnership with agreement := absent }).guard.established false = true ∧
    (concurrenceRule laterAgreement).supported = true ∧ (concurrenceRule laterAgreement).eventAt = some 17 ∧
    (concurrenceRule otherEntry).guard.established false = true ∧
    unresolved (concurrenceRule { agreementCompleted .transferOwnership with registration := {} }) = true ∧
    unresolved (concurrenceRule { agreementCompleted .transferOwnership with
      statuteOtherwiseProvides := .unknown }) = true := by decide

theorem preEntryBindingCases :
    (agreementBindingRule notarial .notarized).supported = true ∧
    (agreementBindingRule { agreementOnly .transferOwnership with
      formEvidence := [form .declaredBeforeRegistry 10] } .declaredBeforeRegistry).supported = true ∧
    (agreementBindingRule { agreementOnly .transferOwnership with
      formEvidence := [form .submittedToRegistry 11] } .submittedToRegistry).supported = true ∧
    (agreementBindingRule { agreementOnly .transferOwnership with
      formEvidence := [form .entryAuthorization 11] } .entryAuthorization).supported = true ∧
    (agreementBindingRule (agreementOnly .transferOwnership) .notarized).guard.established false = true ∧
    (agreementBindingRule wrongAuthorization .entryAuthorization).guard.established false = true ∧
    unresolved (agreementBindingRule { agreementOnly .transferOwnership with formsComplete := .unknown } .notarized) = true := by decide

theorem incorporationCases :
    (incorporationRule incorporation).supported = true ∧
    (previousEntryRule previousEntry).supported = true ∧
    unresolved (previousEntryRule { previousEntry with matchesGBO44 := .unknown }) = true ∧
    (previousEntryRule { previousEntry with matchesGBO44 := .no }).guard.established false = true ∧
    (incorporationRule { incorporation with statuteOtherwiseProvides := .yes }).guard.established false = true ∧
    (incorporationRule { incorporation with describesContentOnly := .no }).guard.established false = true := by decide

theorem releaseCases :
    (releaseRule releaseCompleted).supported = true ∧ (releaseRule releaseCompleted).eventAt = some 15 ∧
    (releaseRule { releaseCompleted with declaration := absent }).guard.established false = true ∧
    (releaseRule { releaseCompleted with declaration := closed (releaseDeclaration .other) }).guard.established false = true ∧
    (releaseRule { releaseCompleted with declarationContinuingAtCompletion := .no }).guard.established false = true ∧
    (releaseOfficeBindingRule toOffice).supported = true ∧
    (releaseOfficeBindingRule toBeneficiary).guard.established false = true ∧
    (releasePermissionBindingRule withPermission).supported = true ∧
    unresolved (releasePermissionBindingRule { withPermission with
      permission := closed { deletionAuthorization with compliesWithGBO := .unknown } }) = true := by decide

theorem thirdRightsCases :
    (requiredConsentRule (.release releaseCompleted) directBurden).supported = true ∧
    (requiredConsentRule (.release releaseCompleted) dominantBurden).supported = true ∧
    (releaseWithThirdRightsRule releaseCompleted ⟨[directBurden], .yes⟩).guard.established false = true ∧
    (requiredConsentRule (.release releaseCompleted) { dominantBurden with thirdRightAffected := .no }).guard.established false = true ∧
    (unaffectedRightRule (.release releaseCompleted) { dominantBurden with thirdRightAffected := .no }).supported = true ∧
    unresolved (requiredConsentRule (.release releaseCompleted) { dominantBurden with thirdRightAffected := .unknown }) = true ∧
    (consentRecipientRule (.release releaseCompleted) (consentOf directBurden (.registry matter.registry))).supported = true ∧
    (irrevocableConsentRule (.release releaseCompleted) (consentOf directBurden (.beneficiary matter.other))).supported = true ∧
    (consentRecipientRule (.release releaseCompleted) (consentOf directBurden (.beneficiary "D"))).guard.established false = true ∧
    unresolved (consentRecipientRule (.release releaseCompleted)
      (consentOf { directBurden with consentBeneficiary := none } (.beneficiary matter.other))) = true ∧
    (releaseWithThirdRightsRule releaseCompleted ⟨[{ dominantBurden with thirdRightAffected := .no }], .yes⟩).supported = true ∧
    unresolved (releaseWithThirdRightsRule releaseCompleted ⟨[], .no⟩) = true := by decide

theorem contentVersusRankCases :
    (contentChangeRule change).supported = true ∧
    (contentChangeWithThirdRightsRule change ⟨[consentOf directBurden (.beneficiary matter.other)], .yes⟩).supported = true ∧
    (contentChangeRule rank).guard.established false = true ∧
    (rankChangeScopeRule rank).supported = true ∧
    (concurrenceRule rank).guard.established false = true := by decide

theorem applicationAtRestrictionIsNotEarlier (app : RegisterApplication) (declaration : ProtectedDeclaration) :
    (app.strictlyBefore declaration app.observation.atTime).established false = true := by
  simp [RegisterApplication.strictlyBefore, occurrenceBy, Guard.all, Guard.established, Guard.check]

theorem protectionCases :
    (dispositionProtectionRule protectedTransfer).supported = true ∧
    (dispositionProtectionRule (protection (.bilateral notarial) 9 13)).supported = true ∧
    (dispositionProtectionRule (protection (.bilateral notarial) 12 11)).guard.established false = true ∧
    (dispositionProtectionRule (protection (.bilateral notarial) 12 12)).guard.established false = true ∧
    (dispositionProtectionRule (protection (.bilateral notarial) 9 11)).guard.established false = true ∧
    (dispositionProtectionRule protectionOtherFile).guard.established false = true ∧
    (dispositionProtectionRule { protectedTransfer with declarationCancelledBeforeRestriction := .yes }).guard.established false = true ∧
    unresolved (dispositionProtectionRule (protection (.bilateral {
      agreementOnly .transferOwnership with formsComplete := .unknown }) 12 13)) = true ∧
    (dispositionProtectionRule protectedRelease).supported = true ∧
    (dispositionProtectionRule protectedChange).supported = true := by decide

private def demo (id description : String) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  { id, description, findings, issues, asOf := some matter.asOf }

private def bindingDemo (id description : String) (facts : AgreementFacts) : PackageCase :=
  demo id description ([BindingForm.notarized, .declaredBeforeRegistry, .submittedToRegistry,
    .entryAuthorization].map (agreementBindingRule facts))

private def releaseDemo (id description : String) (facts : ReleaseFacts) : PackageCase :=
  demo id description [releaseRule facts, releaseOfficeBindingRule facts, releasePermissionBindingRule facts]

private def thirdPartyDemo (id description : String) (burden : ThirdBurden) : PackageCase :=
  let disposition := AffectedDisposition.release releaseCompleted
  demo id description [requiredConsentRule disposition burden, unaffectedRightRule disposition burden,
    consentRecipientRule disposition burden, irrevocableConsentRule disposition burden,
    releaseWithThirdRightsRule releaseCompleted ⟨[burden], .yes⟩]

private def protectionDemo (id description : String) (facts : ProtectionFacts) : PackageCase :=
  demo id description [dispositionProtectionRule facts]

def package : Package := {
  id := "land-register-transactions"
  title := "Sachenrechtliche Einigung, Grundbuch und Verfügungsbeschränkung (§§ 873–878 BGB)"
  cases := [
    demo "GB-EINIGUNG-EINTRAGUNG" "A und B erklären die dingliche Einigung zu t=10. Die deckungsgleiche Eintragung zu t=15 und das Fortbestehen der Einigung sind belegt."
      [concurrenceRule (agreementCompleted .transferOwnership)],
    demo "GB-BELASTUNG" "A und B einigen sich über die bezeichnete Belastung. Die Eintragung betrifft gerade diese Belastung."
      [concurrenceRule (agreementCompleted (.burdenLand "Dienstbarkeit R"))],
    demo "GB-RECHT-UEBERTRAGEN" "Das bezeichnete Recht am Grundstück ist Gegenstand der Einigung und der deckungsgleichen Eintragung."
      [concurrenceRule (agreementCompleted (.transferRight "Dienstbarkeit R"))],
    demo "GB-RECHT-BELASTEN" "Einigung und Eintragung betreffen die Belastung des bestehenden Rechts am Grundstück."
      [concurrenceRule (agreementCompleted (.burdenRight "Dienstbarkeit R"))],
    demo "GB-EINIGUNG-ALLEIN" "Die Einigung ist belegt. Bis zum Bewertungszeitpunkt gab es ausdrücklich keine entsprechende Eintragung."
      [concurrenceRule (agreementOnly .transferOwnership)],
    demo "GB-EINTRAGUNG-ALLEIN" "Die Eintragung ist belegt. Bis zum Bewertungszeitpunkt gab es ausdrücklich keine einschlägige Einigung."
      [concurrenceRule { agreementCompleted .transferOwnership with agreement := absent }],
    demo "GB-EINIGUNG-SPAETER" "Die deckungsgleiche Eintragung zu t=15 besteht bei der beiderseitigen dinglichen Einigung zu t=17 fort."
      [concurrenceRule laterAgreement],
    demo "GB-EINTRAGUNG-FALSCH" "Die einzige festgestellte Eintragung gehört zu einem anderen Grundbuchvorgang."
      [concurrenceRule otherEntry],
    demo "GB-EINTRAGUNG-OFFEN" "Die Einigung ist belegt. Ob eine einschlägige Eintragung vorliegt, bleibt offen."
      [concurrenceRule { agreementCompleted .transferOwnership with registration := {} }],
    demo "GB-EINIGUNG-NICHT-FORT" "Die Einigung bestand beim Eintritt des letzten erforderlichen Ereignisses nach der Fallprämisse nicht fort."
      [concurrenceRule { agreementCompleted .transferOwnership with agreementContinuingAtCompletion := .no }],
    bindingDemo "GB-BINDUNG-NOTAR" "Die Erklärungen zur dinglichen Einigung bei t=10 wurden zu t=11 notariell beurkundet. Die Eintragung steht aus."
      notarial,
    bindingDemo "GB-BINDUNG-VOR-AMT" "A und B geben ihre Erklärungen vor dem zuständigen Grundbuchamt zu t=10 ab. Die Eintragung steht aus."
      { agreementOnly .transferOwnership with formEvidence := [form .declaredBeforeRegistry 10] },
    bindingDemo "GB-BINDUNG-EINGEREICHT" "Die bezeichneten dinglichen Erklärungen sind zu t=11 beim zuständigen Grundbuchamt eingereicht. Die Eintragung steht aus."
      { agreementOnly .transferOwnership with formEvidence := [form .submittedToRegistry 11] },
    bindingDemo "GB-BINDUNG-BEWILLIGUNG" "A überlässt B zu t=11 nachweislich die GBO-gemäße Eintragungsbewilligung. Die dingliche Einigung ist belegt und die Eintragung steht aus."
      { agreementOnly .transferOwnership with formEvidence := [form .entryAuthorization 11] },
    bindingDemo "GB-BINDUNG-ANTRAG-ALLEIN" "A und B haben sich geeinigt. Ein Eintragungsantrag steht fest. Für keine der vier gesetzlichen Bindungsformen liegt der entsprechende Vorgang vor."
      (agreementOnly .transferOwnership),
    bindingDemo "GB-BINDUNG-OFFEN" "A und B haben sich geeinigt. Die Erhebung der möglichen Formen ist unvollständig."
      { agreementOnly .transferOwnership with formsComplete := .unknown },
    bindingDemo "GB-BINDUNG-BEWILLIGUNG-FALSCH" "Die Überlassung der Bewilligung ist nur an C dokumentiert. B ist der andere Teil."
      wrongAuthorization,
    demo "GB-BEZUG-BEWILLIGUNG" "Die Eintragung bezeichnet das Recht durch die Eintragungsbewilligung näher. Ein anderes gesetzliches Erfordernis ist ausdrücklich ausgeschlossen."
      [incorporationRule incorporation],
    demo "GB-BEZUG-ALT" "Die Eintragung nimmt für Einzelheiten auf die bisherige Eintragung Bezug. Die Voraussetzungen des § 44 Abs. 3 Satz 2 GBO sind als Fallprämisse festgestellt."
      [previousEntryRule previousEntry],
    demo "GB-BEZUG-GBO-OFFEN" "Die Eintragung nimmt auf die bisherige Eintragung Bezug. Die Einordnung nach § 44 Abs. 3 Satz 2 GBO bleibt offen."
      [previousEntryRule { previousEntry with matchesGBO44 := .unknown }],
    demo "GB-BEZUG-GESETZ-ANDERS" "Für die nähere Angabe verlangt das Gesetz nach der Fallprämisse eine andere Bezeichnung."
      [incorporationRule { incorporation with statuteOtherwiseProvides := .yes }],
    demo "GB-BEZUG-INHALTSDETAIL-OFFEN" "Die Eintragung nimmt auf die Bewilligung Bezug. Ob nur Einzelheiten des Rechtsinhalts bezeichnet werden, bleibt offen."
      [incorporationRule { incorporation with describesContentOnly := .unknown }],
    releaseDemo "GB-AUFHEBUNG" "A gibt das bezeichnete Recht gegenüber Begünstigtem B zu t=10 auf. Die zum Vorgang gehörende Löschung ist zu t=15 erfolgt und die Erklärung gilt dann fort."
      releaseCompleted,
    releaseDemo "GB-LOESCHUNG-ALLEIN" "Die Löschung steht fest. Eine Erklärung des Berechtigten fehlt nachweislich."
      { releaseCompleted with declaration := absent },
    releaseDemo "GB-AUFGABE-FALSCHER-EMPFAENGER" "A erklärt die Aufgabe allein gegenüber einem unbeteiligten Dritten. Die Löschung ist belegt."
      { releaseCompleted with declaration := closed (releaseDeclaration .other) },
    releaseDemo "GB-AUFGABE-NICHT-FORT" "Die gegenüber dem Begünstigten abgegebene Erklärung gilt bei der Löschung nach der Fallprämisse nicht mehr fort."
      { releaseCompleted with declarationContinuingAtCompletion := .no },
    releaseDemo "GB-AUFGABE-BEGUENSTIGTER" "Die Erklärung geht allein dem Begünstigten zu. Die Löschung steht aus und eine überlassene Löschungsbewilligung fehlt nachweislich."
      toBeneficiary,
    releaseDemo "GB-AUFGABE-AMT" "A erklärt die Aufgabe dem zuständigen Grundbuchamt gegenüber. Die Löschung steht aus."
      toOffice,
    releaseDemo "GB-LOESCHBEWILLIGUNG" "A erklärt die Aufgabe dem B gegenüber und überlässt B die GBO-gemäße Löschungsbewilligung. Die Löschung steht aus."
      withPermission,
    releaseDemo "GB-LOESCHBEWILLIGUNG-GBO-OFFEN" "Die Bewilligung liegt beim Begünstigten. Ihre Vereinbarkeit mit den Anforderungen der GBO ist offen."
      { withPermission with permission := closed { deletionAuthorization with compliesWithGBO := .unknown } },
    thirdPartyDemo "GB-DRITTRECHT-DIREKT" "Das aufzuhebende Recht selbst ist mit Cs Recht belastet. Seine Zustimmung fehlt nachweislich."
      directBurden,
    thirdPartyDemo "GB-DRITTRECHT-ANDERES" "Das Recht steht dem jeweiligen Eigentümer des anderen Grundstücks Q zu. Cs Recht lastet auf Q und wird durch die Aufhebung berührt."
      dominantBurden,
    thirdPartyDemo "GB-DRITTRECHT-UNBERUEHRT" "Cs Recht am herrschenden Grundstück Q bleibt durch die Aufhebung ausdrücklich unberührt."
      { dominantBurden with thirdRightAffected := .no },
    thirdPartyDemo "GB-DRITTRECHT-BETROFFENHEIT-OFFEN" "Ob die Aufhebung Cs Recht am herrschenden Grundstück Q berührt, bleibt offen."
      { dominantBurden with thirdRightAffected := .unknown },
    thirdPartyDemo "GB-ZUSTIMMUNG-AMT" "Das aufzuhebende Recht selbst ist mit Cs Recht belastet. C erklärt seine Zustimmung zu t=12 dem zuständigen Grundbuchamt gegenüber."
      (consentOf directBurden (.registry matter.registry)),
    thirdPartyDemo "GB-ZUSTIMMUNG-BEGUENSTIGTER" "C erklärt dem durch die konkrete Aufhebung Begünstigten B zu t=12 seine Zustimmung."
      (consentOf dominantBurden (.beneficiary matter.other)),
    thirdPartyDemo "GB-ZUSTIMMUNG-FALSCH" "C erklärt seine Zustimmung allein gegenüber D. Die Zustimmung begünstigt nach der Fallprämisse ausschließlich B."
      (consentOf directBurden (.beneficiary "D")),
    thirdPartyDemo "GB-ZUSTIMMUNGSBEGUENSTIGTER-OFFEN" "C erklärt seine Zustimmung gegenüber B. Ob B der durch diese Zustimmung Begünstigte ist, bleibt offen."
      (consentOf { directBurden with consentBeneficiary := none } (.beneficiary matter.other)),
    demo "GB-DRITTRECHTE-NICHT-ERSCHOEPFEND" "Aufgabeerklärung und Löschung stehen fest. Die Erhebung einschlägiger Drittbelastungen ist ausdrücklich unvollständig."
      [releaseWithThirdRightsRule releaseCompleted ⟨[], .no⟩],
    demo "GB-INHALT" "A und B ändern einen Inhalt von R. Einigung und passende Eintragung sind belegt. C stimmt als Inhaber des unmittelbar belastenden Rechts rechtzeitig gegenüber B zu."
      [contentChangeRule change, contentChangeWithThirdRightsRule change ⟨[consentOf directBurden (.beneficiary matter.other)], .yes⟩,
        incorporationRule { incorporation with operation := change.operation }],
    demo "GB-RANG" "R und T tauschen nach dem Fall ausschließlich den Rang. Der übrige Inhalt ihrer Rechte bleibt gleich."
      [contentChangeRule rank, rankChangeScopeRule rank, concurrenceRule rank]
      ["Die Voraussetzungen für die Rangänderung nach § 880 BGB bleiben einer eigenen Prüfung vorbehalten."],
    protectionDemo "GB-878-NACH-BEIDEN" "Die Einigung bindet aufgrund der notariellen Beurkundung zu t=11. Der wirksame Antrag geht zu t=12 ein, die Beschränkung tritt zu t=13 ein."
      protectedTransfer,
    protectionDemo "GB-878-ANTRAG-ZUERST" "Wirksamer Antrag zu t=9, Bindung zu t=11, Beschränkung zu t=13."
      (protection (.bilateral notarial) 9 13),
    protectionDemo "GB-878-DAZWISCHEN" "Die Beschränkung tritt zu t=11 und der Antrag erst zu t=12 ein."
      (protection (.bilateral notarial) 12 11),
    protectionDemo "GB-878-GLEICHZEITIG" "Bindung zu t=11. Antrag und Beschränkung erfolgen zeitgleich zu t=12."
      (protection (.bilateral notarial) 12 12),
    protectionDemo "GB-878-BINDUNG-GLEICHZEITIG" "Wirksamer Antrag zu t=9. Bindung und Beschränkung treten zeitgleich zu t=11 ein."
      (protection (.bilateral notarial) 9 11),
    protectionDemo "GB-878-ANTRAG-FALSCH" "Der einzige Antrag vor der Beschränkung betrifft einen anderen Grundbuchvorgang."
      protectionOtherFile,
    protectionDemo "GB-878-ERKLAERUNG-UNTERGEGANGEN" "Antrag und Bindungsgrund liegen zeitlich vor der Beschränkung. Die Erklärung ist nach der Fallprämisse zuvor wirksam aufgehoben worden."
      { protectedTransfer with declarationCancelledBeforeRestriction := .yes },
    protectionDemo "GB-878-BINDUNG-OFFEN" "Antrag und Beschränkung sind zeitlich bestimmt. Ob die Einigung bei Eintritt der Beschränkung bereits gebunden hat, bleibt offen."
      (protection (.bilateral { agreementOnly .transferOwnership with formsComplete := .unknown }) 12 13),
    protectionDemo "GB-878-LOESCHUNG" "Die Aufgabeerklärung bindet seit ihrer wirksamen Abgabe gegenüber dem Amt zu t=10. Der einschlägige Löschungsantrag ist zu t=12 gestellt und die Beschränkung tritt zu t=13 ein."
      protectedRelease,
    protectionDemo "GB-878-AENDERUNG" "Die Erklärungen zur Inhaltsänderung binden zu t=11. Der passende Antrag ist zu t=12 gestellt und die Beschränkung tritt zu t=13 ein."
      protectedChange]
}

end GermanLegalLean.BGB.LandRegisterTransactions
