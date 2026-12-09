import GermanLegalLean.Statutes.BGB.LandRegisterTransactions

namespace GermanLegalLean.BGB.LandRegisterRank

open PerformanceBreach (Occurrence Record)
open LandRegisterTransactions (Matter BindingForm AgreementForm RegisterRecord RegisterApplication
  RestrictionEvent ThirdBurden BurdensAssessment)

def sameDivisionSource := "bgb.879.1.1.same-section-entry-order"
def differentDivisionSource := "bgb.879.1.2.different-sections-earlier-day"
def equalDaySource := "bgb.879.1.2.equal-day"
def laterAgreementSource := "bgb.879.2.1.later-agreement"
def deviationSource := "bgb.879.3.1.deviation-entry"
def changeSource := "bgb.880.1.1.subsequent-change"
def changeEntrySource := "bgb.880.2.1.agreement-and-registration"
def changeBindingSource := "bgb.880.2.1.binding-reference"
def changeProtectionSource := "bgb.880.2.1.restriction-reference"
def ownerConsentSource := "bgb.880.2.2.owner-consent"
def ownerRecipientSource := "bgb.880.2.3.owner-consent-recipient"
def ownerIrrevocableSource := "bgb.880.2.3.owner-consent-irrevocability"
def thirdConsentSource := "bgb.880.3.1.third-rights"
def survivesReleaseSource := "bgb.880.4.1.rank-survives-release"
def intermediateRankSource := "bgb.880.5.1.intermediate-right"
def reserveSource := "bgb.881.1.1.reserve-priority"
def reserveEntrySource := "bgb.881.2.1.reservation-entry"
def reserveTransferSource := "bgb.881.3.1.reservation-transfer"
def reserveLimitSource := "bgb.881.4.1.limit-priority"
def capSource := "bgb.882.1.compensation-cap"
def capEntrySource := "bgb.882.2.cap-entry"

private def finding (id : String) (sources : List String) (subject outcome : String)
    (guard : Guard) (time : Option Tick := none) : Branch String :=
  ⟨id, sources, subject, outcome, guard, if guard.established then time else none⟩

private def optionGuard (value : Option α) (expected : String) (sources : List String)
    (check : α → Guard) : Guard :=
  match value with | some known => check known | none => .fact expected .unknown sources

private def before (earlier : Occurrence) (later : Tick) (label : String) (sources : List String) : Guard :=
  .all [earlier.observed later label sources,
    .check s!"Ereignis bei t={earlier.atTime} liegt strikt vor t={later}" (earlier.atTime < later)]

inductive Relation where
  | first | equal | second
  deriving BEq, Repr

def Relation.ofOrders (a b : Nat) : Relation :=
  match compare a b with | .lt => .first | .eq => .equal | .gt => .second

def Relation.describe (relation : Relation) (first second : String) : String :=
  match relation with
  | .first => s!"{first} steht im Rang vor {second}."
  | .second => s!"{second} steht im Rang vor {first}."
  | .equal => s!"{first} und {second} haben gleichen Rang."

structure RegisteredRight where
  id : String
  parcel : String
  registry : String
  entry : Occurrence
  division : Option Nat := none
  entryOrderInDivision : Option Nat := none
  recordedDay : Option Nat := none
  currentBurden : Evidence := .unknown
  deriving Repr

structure RankPair where
  id : String
  first : RegisteredRight
  second : RegisteredRight
  asOf : Tick
  deriving Repr

def RankPair.inScope (p : RankPair) (source : String) : Guard := .all [
  .check "Zwei verschiedene Rechte im Grundbuch desselben Grundstücks sind bezeichnet"
    (!p.id.isEmpty && !p.first.id.isEmpty && !p.second.id.isEmpty && p.first.id != p.second.id &&
      !p.first.parcel.isEmpty && p.first.parcel == p.second.parcel &&
      !p.first.registry.isEmpty && p.first.registry == p.second.registry),
  p.first.entry.observed p.asOf s!"Eintragung von {p.first.id}" [source],
  p.second.entry.observed p.asOf s!"Eintragung von {p.second.id}" [source],
  .fact s!"{p.first.id} belastet das bezeichnete Grundstück zum Bewertungszeitpunkt" p.first.currentBurden [source],
  .fact s!"{p.second.id} belastet das bezeichnete Grundstück zum Bewertungszeitpunkt" p.second.currentBurden [source]]

def RankPair.divisionGuard (p : RankPair) (same : Bool) (source : String) : Guard :=
  optionGuard ((·, ·) <$> p.first.division <*> p.second.division) "Grundbuchabteilungen beider Eintragungen" [source]
    fun (a, b) => .check "Die eingetragenen Abteilungen entsprechen dem geprüften Rangpfad" ((a == b) == same)

def sameDivisionRule (p : RankPair) (expected : Relation) : Branch String :=
  finding s!"rank-same-division-{reprStr expected}" [sameDivisionSource] p.id
    ("Ausgangsrang aus der Eintragungsreihenfolge. " ++ expected.describe p.first.id p.second.id)
    (.all [p.inScope sameDivisionSource, p.divisionGuard true sameDivisionSource,
      optionGuard ((·, ·) <$> p.first.entryOrderInDivision <*> p.second.entryOrderInDivision)
        "Eintragungsfolge beider Rechte in ihrer gemeinsamen Abteilung" [sameDivisionSource] fun (a, b) =>
        if a == b then .fact "Zwei verschiedene Rechte mit derselben Folgenummer in derselben Abteilung"
          .disputed [sameDivisionSource]
        else .check "Vergleich der Eintragungsfolge in derselben Abteilung" (Relation.ofOrders a b == expected)])

def differentDivisionsRule (p : RankPair) (expected : Relation) : Branch String :=
  let source := if expected == .equal then equalDaySource else differentDivisionSource
  finding s!"rank-cross-division-{reprStr expected}" [source] p.id
    ("Ausgangsrang aus den im Grundbuch angegebenen Tagen. " ++ expected.describe p.first.id p.second.id)
    (.all [p.inScope source, p.divisionGuard false source,
      optionGuard ((·, ·) <$> p.first.recordedDay <*> p.second.recordedDay)
        "Im Grundbuch angegebene Eintragungstage beider Rechte" [source] fun (a, b) =>
        .check "Vergleich der tatsächlich angegebenen Eintragungstage" (Relation.ofOrders a b == expected)])

structure LaterAgreement where
  observation : Occurrence
  right : String
  qualifiedAgreementUnder873 : Evidence := .unknown
  deriving Repr

inductive PairMember where
  | first | second
  deriving Repr

def laterAgreementRule (p : RankPair) (member : PairMember) (agreement : Record LaterAgreement) : Branch String :=
  let right := match member with | .first => p.first | .second => p.second
  finding "rank-later-agreement" [laterAgreementSource, LandRegisterTransactions.agreementSource] right.id
    "Für den Ausgangsrang ist die Eintragung dieses Rechts auch bei späterer dinglicher Einigung maßgeblich."
    (.all [p.inScope laterAgreementSource,
      agreement.guard "Spätere Einigung nach § 873" [laterAgreementSource] fun a => .all [
        a.observation.observed p.asOf "Dingliche Einigung" [laterAgreementSource],
        .check "Die Einigung betrifft gerade dieses Recht" (a.right == right.id),
        .check "Die rechtlich maßgebliche Einigung liegt nach der Eintragung des bezeichneten Rechts"
          (right.entry.atTime < a.observation.atTime),
        .fact "Einigung ist nach § 873 für den Erwerb dieses Rechts erforderlich und zustande gekommen"
          a.qualifiedAgreementUnder873 [laterAgreementSource]]])

structure DeviationEntry where
  observation : Occurrence
  pair : String
  relation : Relation
  verified : Evidence := .unknown
  deriving Repr

def deviationRule (p : RankPair) (relation : Relation) (legallyDetermined : Evidence)
    (entry : Record DeviationEntry) : Branch String :=
  finding "rank-deviation-entry" [deviationSource] p.id
    ("Die Eintragungsvoraussetzung für die abweichende Rangbestimmung ist belegt. " ++ relation.describe p.first.id p.second.id)
    (.all [p.inScope deviationSource,
      .fact "Abweichende Rangbestimmung für gerade diese Rechte ist im Übrigen rechtlich festgestellt"
        legallyDetermined [deviationSource],
      entry.guard "Eintragung der abweichenden Rangbestimmung" [deviationSource] fun saved => .all [
        saved.observation.observed p.asOf "Eintragung des abweichenden Ranges" [deviationSource],
        .check "Eintragung betrifft genau die bezeichneten Rechte und den festgelegten abweichenden Rang"
          (saved.pair == p.id && saved.relation == relation),
        .fact "Passende Rangbestimmung ist in das zuständige Grundbuch eingetragen" saved.verified [deviationSource]]])

inductive RetreatingKind where
  | mortgage | landCharge | rentCharge | other | unknown | disputed
  deriving Repr

def RetreatingKind.requiresOwnerConsent : RetreatingKind → Evidence
  | .mortgage | .landCharge | .rentCharge => .yes
  | .other => .no
  | .unknown => .unknown
  | .disputed => .disputed

structure RankAgreement where
  observation : Occurrence
  matter : String
  retreating : String
  advancing : String
  retreatingHolder : String
  advancingHolder : String
  legallyQualified : Evidence := .unknown
  deriving Repr

inductive OwnerRecipient where
  | office (registry : String)
  | participant (person : String)
  | other | unknown | disputed
  deriving Repr

structure OwnerConsent where
  observation : Occurrence
  matter : String
  owner : String
  recipient : OwnerRecipient
  ownerAtDeclaration : Evidence := .unknown
  effectiveConsent : Evidence := .unknown
  deriving Repr

structure RankChange where
  matter : Matter
  retreating : String
  advancing : String
  kind : RetreatingKind := .unknown
  originalRanksEstablished : Evidence := .unknown
  agreement : Record RankAgreement := {}
  entry : Record RegisterRecord := {}
  continuingAgreementAtCompletion : Evidence := .unknown
  forms : List AgreementForm := []
  formsComplete : Evidence := .unknown
  ownerConsent : Record OwnerConsent := {}
  thirdBurdens : BurdensAssessment := {}
  deriving Repr

def RankChange.scope (f : RankChange) : Guard := .all [f.matter.identified,
  .check "Zwei verschiedene Rechte und die Rollen der Berechtigten sind bestimmt"
    (!f.retreating.isEmpty && !f.advancing.isEmpty && f.retreating != f.advancing),
  .fact "Der bisherige Rang der bezeichneten Rechte an demselben Grundstück ist festgestellt"
    f.originalRanksEstablished [changeSource]]

def changeOptionRule (f : RankChange) : Branch String :=
  finding "rank-change-option" [changeSource] f.matter.id "Ein bestehendes Rangverhältnis dieser Rechte kann nachträglich geändert werden."
    f.scope

def RankChange.agreementAt (f : RankChange) (time : Tick) (strict : Bool := false) : Guard :=
  f.agreement.guard "Einigung über die konkrete Rangänderung" [changeEntrySource] fun a => .all [
    (if strict then before a.observation time "Einigung zum Rang" [changeEntrySource]
      else a.observation.observed time "Einigung zum Rang" [changeEntrySource]),
    .check "Einigung ist dem konkreten Rangverfahren, den Rechten und den beiden richtigen Berechtigten zugeordnet"
      (a.matter == f.matter.id && a.retreating == f.retreating && a.advancing == f.advancing &&
        a.retreatingHolder == f.matter.holder && a.advancingHolder == f.matter.other),
    .fact "Wirksame dingliche Einigung der beiden Rangberechtigten" a.legallyQualified [changeEntrySource]]

def RankChange.entryAt (f : RankChange) (time : Tick) : Guard :=
  LandRegisterTransactions.matchingRegisterRecord f.entry f.matter .entry time changeEntrySource

def RankChange.completion (f : RankChange) : Option Tick := do
  let agreement ← f.agreement.selected
  let entry ← f.entry.selected
  return max agreement.observation.atTime entry.observation.atTime

def RankChange.concurrence (f : RankChange) (time : Tick) : Guard := .all [
  f.scope, f.agreementAt time, f.entryAt time,
  .fact "Die Einigung besteht beim letzten von Einigung und Eintragung fort"
    f.continuingAgreementAtCompletion [changeEntrySource]]

def changeConcurrenceRule (f : RankChange) : Branch String :=
  finding "rank-change-concurrence" [changeEntrySource] f.matter.id
    "Einigung der Rangberechtigten und passende Eintragung der Rangänderung sind belegt."
    (f.concurrence f.matter.asOf) f.completion

def RankChange.formAt (f : RankChange) (time : Tick) (mode : Option BindingForm) (strict : Bool) : Guard :=
  let eligible := match mode with | none => f.forms | some form => f.forms.filter (·.mode == form)
  .any (.fact "Weiterer erforderlicher Formnachweis zur konkreten Rangeinigung"
      (absentEvidence f.formsComplete) [changeBindingSource] ::
    eligible.map (fun entry => entry.attested f.matter time strict))

def changeBindingRule (f : RankChange) (mode : BindingForm) : Branch String :=
  let time := f.matter.asOf
  finding s!"rank-change-binding-{reprStr mode}" [changeBindingSource, mode.source] f.matter.id
    s!"Für die Einigung über die Rangänderung ist der Bindungsgrund vor Eintragung belegt durch {mode.label}."
    (.all [f.scope, f.agreementAt time, .deny (f.entryAt time), f.formAt time (some mode) false])

structure ChangeProtection where
  change : RankChange
  application : Record RegisterApplication := {}
  restriction : Record RestrictionEvent := {}
  declarationCancelledBeforeRestriction : Evidence := .unknown
  deriving Repr

def changeProtectionGuard (f : ChangeProtection) : Guard :=
  let m := f.change.matter
  f.restriction.guard "Konkrete spätere Verfügungsbeschränkung" [changeProtectionSource] fun r =>
    let t := r.observation.atTime
    .all [f.change.scope, r.observation.observed m.asOf "Verfügungsbeschränkung" [changeProtectionSource],
      .check "Die Beschränkung betrifft gerade diese Rangänderung und einen an ihr Berechtigten"
        (r.matter == m.id && (r.restrictedPerson == m.holder || r.restrictedPerson == m.other)),
      .fact "Die Beschränkung erfasst die im Rangverfahren untersuchte Verfügung gerade dieser Person"
        r.affectsThisDisposition [changeProtectionSource],
      f.change.agreementAt t true, f.change.formAt t none true,
      .deny (.fact "Die Erklärung war vor der Beschränkung untergegangen"
        f.declarationCancelledBeforeRestriction [changeProtectionSource]),
      f.application.guard "Einschlägiger und rechtzeitig gestellter Eintragungsantrag" [changeProtectionSource] fun a => .all [
        before a.observation t "Eintragungsantrag" [changeProtectionSource],
        .check "Antrag ist auf Eintragung gerade dieser Rangänderung beim zuständigen Amt gerichtet"
          (a.matter == m.id && a.registry == m.registry && a.action == .entry),
        .fact "Der Antrag wurde verfahrensrechtlich wirksam gestellt" a.effectiveApplication [changeProtectionSource]]]

def changeProtectionRule (f : ChangeProtection) : Branch String :=
  finding "rank-change-protection" [changeProtectionSource, LandRegisterTransactions.restrictionSource] f.change.matter.id
    "§ 878 schützt die Erklärung zur Rangänderung vor der Folge der konkret bezeichneten späteren Beschränkung."
    (changeProtectionGuard f) (f.restriction.selected.map (·.observation.atTime))

def RankChange.ownerConsentNeeded (f : RankChange) : Guard :=
  .fact "Zurücktretendes Recht ist eine Hypothek, Grundschuld oder Rentenschuld"
    f.kind.requiresOwnerConsent [ownerConsentSource]

def ownerConsentRequiredRule (f : RankChange) : Branch String :=
  finding "rank-owner-consent-required" [ownerConsentSource] f.retreating
    "Die Zustimmung des Grundstückseigentümers zum Zurücktreten dieses Grundpfandrechts ist erforderlich."
    (.all [f.scope, f.ownerConsentNeeded])

def OwnerRecipient.allowed (recipient : OwnerRecipient) (m : Matter) : Guard :=
  match recipient with
  | .office registry => .check "Zustimmung ist an das zuständige Grundbuchamt gerichtet" (registry == m.registry)
  | .participant person => .check "Zustimmung ist an einen der am Rangwechsel Beteiligten gerichtet"
      (person == m.holder || person == m.other)
  | .other => .bottom
  | .unknown => .fact "Empfänger der Eigentümerzustimmung" .unknown [ownerRecipientSource]
  | .disputed => .fact "Empfänger der Eigentümerzustimmung" .disputed [ownerRecipientSource]

def RankChange.ownerConsentAt (f : RankChange) (time : Tick) : Guard :=
  f.ownerConsent.guard "Zustimmung des Eigentümers" [ownerConsentSource, ownerRecipientSource] fun c => .all [
    c.observation.observed time "Eigentümerzustimmung" [ownerConsentSource],
    .check "Eigentümerperson und derselbe Rangvorgang sind bezeichnet" (!c.owner.isEmpty && c.matter == f.matter.id),
    .fact "Erklärende Person ist Eigentümerin des bezeichneten Grundstücks bei Erklärung"
      c.ownerAtDeclaration [ownerConsentSource],
    c.recipient.allowed f.matter,
    .fact "Die Zustimmung zur bezeichneten Rangänderung ist wirksam erklärt" c.effectiveConsent [ownerRecipientSource]]

def ownerConsentRecipientRule (f : RankChange) : Branch String :=
  finding "rank-owner-consent-recipient" [ownerRecipientSource] f.retreating
    "Die erforderliche Eigentümerzustimmung ist gegenüber dem Grundbuchamt oder einem Beteiligten abgegeben."
    (.all [f.scope, f.ownerConsentNeeded, f.ownerConsentAt f.matter.asOf])

def ownerConsentIrrevocableRule (f : RankChange) : Branch String :=
  finding "rank-owner-consent-irrevocable" [ownerIrrevocableSource] f.retreating
    "Die wirksame Eigentümerzustimmung nach § 880 ist unwiderruflich."
    (.all [f.scope, f.ownerConsentNeeded, f.ownerConsentAt f.matter.asOf])

def RankChange.thirdBurdenScope (f : RankChange) (burden : ThirdBurden) : Guard :=
  let branch := match burden.position with
    | .directlyOnRight => Guard.top
    | .onDominantParcel parcel => .all [
        .check "Drittrecht belastet ein anderes herrschendes Grundstück" (!parcel.isEmpty && parcel != f.matter.parcel),
        .fact "Das zurücktretende Recht steht dem jeweiligen Eigentümer dieses anderen Grundstücks zu"
          burden.benefitedOwnerOfOtherParcel [thirdConsentSource]]
  .all [f.scope, .check "Dritter und Drittrecht des zurücktretenden Rechts sind konkret bezeichnet"
      (!burden.right.isEmpty && !burden.holder.isEmpty && burden.holder != f.matter.holder),
    .fact "Drittbelastung ist konkret mit dem zurücktretenden Recht verknüpft"
      burden.burdenExistsForThisDisposition [thirdConsentSource], branch]

def RankChange.thirdConsentNeeded (f : RankChange) (burden : ThirdBurden) : Guard :=
  .all [f.thirdBurdenScope burden, match burden.position with
  | .directlyOnRight => .top
  | .onDominantParcel _ => .fact "Die Rangänderung berührt das Drittrecht am herrschenden Grundstück"
      burden.thirdRightAffected [thirdConsentSource]]

def changeThirdPartyConsentRule (f : RankChange) (burden : ThirdBurden) : Branch String :=
  finding "rank-third-consent-required" [thirdConsentSource, burden.position.source] burden.right
    s!"Zustimmung von {burden.holder} ist nach § 876 entsprechend erforderlich."
    (f.thirdConsentNeeded burden)

def changeThirdConsentExceptedRule (f : RankChange) (burden : ThirdBurden) : Branch String :=
  finding "rank-third-consent-unaffected" [thirdConsentSource, LandRegisterTransactions.unaffectedSource] burden.right
    "Die Zustimmung zum Rangwechsel ist für das unberührte Drittrecht am herrschenden Grundstück entbehrlich."
    (.all [f.thirdBurdenScope burden,
      .check "Belastung betrifft das herrschende Grundstück" (match burden.position with | .onDominantParcel _ => true | _ => false),
      .deny (.fact "Das Drittrecht wird durch die Rangänderung berührt" burden.thirdRightAffected [thirdConsentSource])])

def RankChange.thirdConsentAt (f : RankChange) (b : ThirdBurden) (time : Tick) : Guard :=
  b.consent.guard "Nach § 876 entsprechende Zustimmung des Dritten" [thirdConsentSource] fun c => .all [
    c.observation.observed time "Drittzustimmung" [thirdConsentSource],
    .check "Zustimmung ist dem Drittrecht, seinem Inhaber und dieser Rangänderung zugeordnet"
      (c.matter == f.matter.id && c.thirdRight == b.right && c.declarant == b.holder),
    c.recipient.allowed f.matter LandRegisterTransactions.consentRecipientSource b.consentBeneficiary,
    .fact "Der Dritte hat wirksam zu dieser Rangänderung zugestimmt" c.effectiveConsent [thirdConsentSource]]

def changeThirdConsentEffectRule (f : RankChange) (b : ThirdBurden) : Branch String :=
  finding "rank-third-consent-effect" [thirdConsentSource, LandRegisterTransactions.consentRecipientSource,
    LandRegisterTransactions.irrevocableSource] b.right
    "Die erforderliche Drittzustimmung wurde dem richtigen Empfänger gegenüber erklärt und ist unwiderruflich."
    (.all [f.thirdConsentNeeded b, f.thirdConsentAt b f.matter.asOf])

def RankChange.thirdRightsClearedAt (f : RankChange) (time : Tick) : Guard :=
  .all (.deny (.fact "Eine weitere relevante Drittbelastung steht ohne geprüfte Zustimmung im Raum"
    (absentEvidence f.thirdBurdens.allRelevantIdentified) [thirdConsentSource]) ::
    f.thirdBurdens.identified.map fun b => .any [.deny (f.thirdConsentNeeded b), f.thirdConsentAt b time])

def RankChange.completedAt (f : RankChange) (time : Tick) : Guard :=
  .all [f.concurrence time,
    optionGuard f.completion "Zeitpunkt für die bis dahin erforderlichen Zustimmungen" [changeEntrySource] fun t => .all [
      .any [.deny f.ownerConsentNeeded, f.ownerConsentAt t], f.thirdRightsClearedAt t]]

def completedChangeRule (f : RankChange) : Branch String :=
  finding "rank-completed-change" [changeEntrySource, ownerConsentSource, thirdConsentSource] f.matter.id
    "Einigung, Eintragung und die bis dahin erforderlichen Zustimmungen sind für die bestimmte Rangänderung belegt."
    (f.completedAt f.matter.asOf) f.completion

structure SubsequentRelease where
  observation : Occurrence
  matter : String
  right : String
  effectiveLegalTransaction : Evidence := .unknown
  deriving Repr

def retainedRankRule (f : RankChange) (release : Record SubsequentRelease) : Branch String :=
  finding "rank-retained-after-release" [survivesReleaseSource] f.advancing
    "Die spätere rechtsgeschäftliche Aufhebung des zurückgetretenen Rechts beseitigt den dem vortretenden Recht eingeräumten Rang nicht."
    (.all [f.completedAt f.matter.asOf,
      release.guard "Spätere rechtsgeschäftliche Aufhebung des zurückgetretenen Rechts" [survivesReleaseSource] fun r => .all [
        r.observation.observed f.matter.asOf "Wirksame Aufhebung" [survivesReleaseSource],
        .check "Aufhebung betrifft das zurückgetretene und gerade zugeordnete Recht"
          (r.matter == f.matter.id && r.right == f.retreating),
        .fact "Das zurückgetretene Recht wurde wirksam durch Rechtsgeschäft aufgehoben"
          r.effectiveLegalTransaction [survivesReleaseSource],
        optionGuard f.completion "Zeitpunkt der vorherigen Rangänderung" [survivesReleaseSource] fun t =>
          .check "Rechtsgeschäftliche Aufhebung liegt nach der Rangänderung" (t < r.observation.atTime)]])
    (release.selected.map (·.observation.atTime))

structure IntermediateRight where
  right : String
  matter : String
  betweenBeforeChange : Evidence := .unknown
  deriving Repr

def protectedIntermediateRankRule (f : RankChange) (middle : IntermediateRight) : Branch String :=
  finding "rank-intermediate-unaffected" [intermediateRankSource] middle.right
    "Der Rangwechsel zwischen den beiden bezeichneten Rechten berührt das festgestellte Zwischenrecht nicht."
    (.all [f.completedAt f.matter.asOf,
      .check "Zwischenrecht ist von beiden Rechten verschieden und gehört zur Rangänderung"
        (!middle.right.isEmpty && middle.right != f.retreating && middle.right != f.advancing && middle.matter == f.matter.id),
      .fact "Recht steht unmittelbar vor der Änderung im Rang zwischen dem zurücktretenden und dem vortretenden Recht"
        middle.betweenBeforeChange [intermediateRankSource]]) f.completion

structure ReservationEntry where
  observation : Occurrence
  matter : String
  registry : String
  atRight : String
  extent : String
  exactReservation : Evidence := .unknown
  deriving Repr

structure Reservation where
  matter : Matter
  yieldingRight : String
  extent : String
  declaration : Occurrence
  originalEncumbrance : Occurrence
  holderIsOwner : Evidence := .unknown
  declaredWithEncumbrance : Evidence := .unknown
  legallyDeterminateExtent : Evidence := .unknown
  entry : Record ReservationEntry := {}
  deriving Repr

def Reservation.optionAt (f : Reservation) (time : Tick) : Guard := .all [f.matter.identified,
  .check "Zurücktretendes Recht und Umfang des späteren Rechts sind bezeichnet"
    (!f.yieldingRight.isEmpty && !f.extent.isEmpty),
  f.originalEncumbrance.observed time "Ursprüngliche Grundstücksbelastung" [reserveSource],
  f.declaration.observed f.originalEncumbrance.atTime "Vorbehalt erklärt" [reserveSource],
  .fact "Der Erklärende war bei der Vorbehaltserklärung Eigentümer des bezeichneten Grundstücks"
    f.holderIsOwner [reserveSource],
  .fact "Der Vorbehalt wurde als Teil der bezeichneten Grundstücksbelastung erklärt"
    f.declaredWithEncumbrance [reserveSource],
  .fact "Umfang des künftigen Rechts ist rechtlich bestimmt" f.legallyDeterminateExtent [reserveSource]]

def reservationOptionRule (f : Reservation) : Branch String :=
  finding "rank-reservation-option" [reserveSource] f.matter.id
    "Der Eigentümer kann sich bei dieser Belastung die vorrangige Eintragung eines Rechts im bestimmten Umfang vorbehalten."
    (f.optionAt f.matter.asOf)

def Reservation.registeredAt (f : Reservation) (time : Tick) : Guard := .all [f.optionAt time,
  f.entry.guard "Eintragung des bestimmten Rangvorbehalts" [reserveEntrySource] fun e => .all [
    e.observation.observed time "Vorbehalt eingetragen" [reserveEntrySource],
    .check "Rangvorbehalt steht beim zurücktretenden Recht im zuständigen Grundbuch"
      (e.matter == f.matter.id && e.registry == f.matter.registry && e.atRight == f.yieldingRight && e.extent == f.extent),
    .fact "Genau der bezeichnete Vorbehalt ist im Grundbuch eingetragen" e.exactReservation [reserveEntrySource]]]

def reservationEntryRule (f : Reservation) : Branch String :=
  finding "rank-reservation-entry" [reserveEntrySource] f.yieldingRight
    "Der Vorbehalt im bestimmten Umfang ist beim zurücktretenden Recht eingetragen."
    (f.registeredAt f.matter.asOf) (f.entry.selected.map (·.observation.atTime))

structure OwnershipTransfer where
  observation : Occurrence
  matter : String
  parcel : String
  previousOwner : String
  newOwner : String
  effectiveTransfer : Evidence := .unknown
  reservationExistsAtTransfer : Evidence := .unknown
  deriving Repr

def OwnershipTransfer.transfersReservedPower (transfer : OwnershipTransfer) (reservation : Reservation)
    (time : Tick) : Guard := .all [
  transfer.observation.observed time "Rechtswirksame Veräußerung" [reserveTransferSource],
  reservation.registeredAt transfer.observation.atTime,
  .check "Derselbe Vorbehalt und dasselbe Grundstück sind dem Eigentumsübergang zugeordnet"
    (transfer.matter == reservation.matter.id && transfer.parcel == reservation.matter.parcel &&
      transfer.previousOwner == reservation.matter.holder && !transfer.newOwner.isEmpty && transfer.newOwner != transfer.previousOwner),
  .fact "Das Eigentum ist auf den bezeichneten Erwerber übergegangen"
    transfer.effectiveTransfer [reserveTransferSource],
  .fact "Die eingetragene Befugnis besteht im Zeitpunkt des Eigentumsübergangs fort"
    transfer.reservationExistsAtTransfer [reserveTransferSource]]

def reservationTransferRule (f : Reservation) (transfer : OwnershipTransfer) : Branch String :=
  finding "rank-reservation-transfer" [reserveTransferSource] f.matter.id
    s!"Die vorbehaltene Befugnis geht mit der Veräußerung auf {transfer.newOwner} über."
    (transfer.transfersReservedPower f f.matter.asOf) (some transfer.observation.atTime)

inductive ExerciseBy where
  | originalOwner (stillOwner : Evidence)
  | successor (transfer : OwnershipTransfer) (stillOwner : Evidence)
  deriving Repr

structure PriorityEntry where
  observation : Occurrence
  matter : String
  right : String
  actor : String
  authority : ExerciseBy
  matchesReservedScope : Evidence := .unknown
  enteredWithReservedPriority : Evidence := .unknown
  deriving Repr

def Reservation.exercised (f : Reservation) (p : PriorityEntry) : Guard :=
  let t := p.observation.atTime
  let authorized := match p.authority with
    | .originalOwner stillOwner => .all [
        .check "Ursprünglicher Vorbehaltsberechtigter nutzt den Vorbehalt" (p.actor == f.matter.holder),
        .fact "Ursprünglicher Eigentümer bleibt im Zeitpunkt der Ausnutzung berechtigt" stillOwner [reserveSource]]
    | .successor transfer stillOwner => .all [transfer.transfersReservedPower f t,
        .check "Der festgestellte Erwerber nutzt den Vorbehalt" (p.actor == transfer.newOwner),
        .fact "Der Grundstückserwerber bleibt im Zeitpunkt der Ausnutzung berechtigt" stillOwner [reserveTransferSource]]
  .all [f.registeredAt t, p.observation.observed f.matter.asOf "Eintragung des bevorrechtigten Rechts" [reserveLimitSource],
    .check "Ausnutzung betrifft diesen Vorbehalt und ein anderes bestimmtes Recht"
      (p.matter == f.matter.id && !p.right.isEmpty && p.right != f.yieldingRight),
    authorized,
    .fact "Das eingetragene neue Recht entspricht der bestimmten Befugnis aus dem Vorbehalt"
      p.matchesReservedScope [reserveSource],
    .fact "Das neue Recht ist mit dem beanspruchten Vorrang unter Nutzung des Vorbehalts eingetragen"
      p.enteredWithReservedPriority [reserveLimitSource]]

structure InterveningBurden where
  observation : Occurrence
  reservation : String
  parcel : String
  right : String
  effectiveEncumbrance : Evidence := .unknown
  correspondingReservation : Evidence := .unknown
  deriving Repr

structure PrioritySlice where
  id : String
  concernsReservedPriority : Evidence := .unknown
  excessHarmFromInterveningBurden : Evidence := .unknown
  deriving Repr

structure LimitFacts where
  reservation : Reservation
  priority : PriorityEntry
  intervening : Record InterveningBurden := {}
  slice : PrioritySlice
  deriving Repr

def LimitFacts.inScope (f : LimitFacts) : Guard := .all [f.reservation.exercised f.priority,
  .check "Der geprüfte Teilumfang ist bestimmt" !f.slice.id.isEmpty,
  .fact "Der bezeichnete Teil betrifft den beanspruchten Vorrang dieses Rechts"
    f.slice.concernsReservedPriority [reserveLimitSource],
  f.intervening.guard "Zwischenbelastung mit einem Recht ohne entsprechenden Vorbehalt" [reserveLimitSource] fun b => .all [
    before b.observation f.priority.observation.atTime "Wirksame Zwischenbelastung" [reserveLimitSource],
    .check "Zwischenbelastung liegt nach der ursprünglichen Grundstücksbelastung"
      (f.reservation.originalEncumbrance.atTime < b.observation.atTime),
    f.reservation.registeredAt b.observation.atTime,
    .check "Zwischenbelastung betrifft das bezeichnete Grundstück und ein drittes konkretes Recht"
      (b.reservation == f.reservation.matter.id && b.parcel == f.reservation.matter.parcel &&
        !b.right.isEmpty && b.right != f.priority.right && b.right != f.reservation.yieldingRight),
    .fact "Rechtlich wirksame Zwischenbelastung mit diesem Recht" b.effectiveEncumbrance [reserveLimitSource],
    .deny (.fact "Die Zwischenbelastung enthält einen entsprechenden Rangvorbehalt"
      b.correspondingReservation [reserveLimitSource])]]

def LimitFacts.excessHarm (f : LimitFacts) : Guard :=
  .fact "Zwischenbelastung würde das vorbehaltsbelastete Recht in genau diesem Teil über den Vorbehalt hinaus beeinträchtigen"
    f.slice.excessHarmFromInterveningBurden [reserveLimitSource]

def limitReservedPriorityRule (f : LimitFacts) : Branch String :=
  finding "rank-reserved-priority-limited" [reserveLimitSource] f.slice.id
    s!"Der beanspruchte Vorrang wirkt nach § 881 Abs. 4 im bezeichneten Teil gegenüber {f.reservation.yieldingRight} nicht."
    (.all [f.inScope, f.excessHarm]) (some f.priority.observation.atTime)

def unaffectedReservedPriorityRule (f : LimitFacts) : Branch String :=
  finding "rank-reserved-priority-other-slice" [reserveLimitSource] f.slice.id
    "In diesem Teilumfang ist die über den Vorbehalt hinausgehende Beeinträchtigung ausdrücklich ausgeschlossen."
    (.all [f.inScope, .deny f.excessHarm]) (some f.priority.observation.atTime)

structure CapEntry where
  observation : Occurrence
  right : String
  parcel : String
  registry : String
  amountInEuroCents : Nat
  verified : Evidence := .unknown
  deriving Repr

structure CompensationFacts where
  matter : Matter
  right : String
  currentEncumbrance : Evidence := .unknown
  valueReplacementFromAuctionProceeds : Evidence := .unknown
  specifiedAmountInEuroCents : Option Nat := none
  amountLegallyDetermined : Evidence := .unknown
  entry : Record CapEntry := {}
  deriving Repr

def CompensationFacts.eligible (f : CompensationFacts) : Guard := .all [f.matter.identified,
  .check "Ersatzberechtigtes Recht ist konkret bezeichnet" !f.right.isEmpty,
  .fact "Das Recht belastet das bezeichnete Grundstück" f.currentEncumbrance [capSource],
  .fact "Beim Erlöschen gerade dieses Rechts durch Zuschlag wäre sein Wert nach den Zwangsversteigerungsvorschriften aus dem Erlös zu ersetzen"
    f.valueReplacementFromAuctionProceeds [capSource]]

def compensationOptionRule (f : CompensationFacts) : Branch String :=
  finding "rank-compensation-cap-option" [capSource] f.right
    "Für das bezeichnete Recht kann ein Höchstbetrag des Wertersatzes nach § 882 bestimmt werden."
    f.eligible

def compensationCapRule (f : CompensationFacts) : Branch String :=
  let description := match f.specifiedAmountInEuroCents with
    | some cents => s!"Der bestimmte Höchstbetrag des Wertersatzes von {cents} Eurocent ist für dieses Recht eingetragen."
    | none => "Der bestimmte Höchstbetrag des Wertersatzes ist für dieses Recht eingetragen."
  finding "rank-compensation-cap-entry" [capEntrySource, capSource] f.right description
    (.all [f.eligible, .fact "Der Höchstbetrag für dieses Recht ist rechtlich bestimmt"
      f.amountLegallyDetermined [capSource],
      optionGuard f.specifiedAmountInEuroCents "Bestimmter Höchstbetrag in Eurocent" [capEntrySource] fun amount =>
        f.entry.guard "Eintragung gerade dieses Höchstbetrags" [capEntrySource] fun e => .all [
          e.observation.observed f.matter.asOf "Eingetragener Höchstbetrag" [capEntrySource],
          .check "Grundbuchvorgang erfasst Betrag, Recht und Grundstück im passenden Amt"
            (e.right == f.right && e.parcel == f.matter.parcel && e.registry == f.matter.registry && e.amountInEuroCents == amount),
          .fact "Eintragung des Höchstbetrags steht für den konkreten Vorgang fest" e.verified [capEntrySource]]])
    (f.entry.selected.map (·.observation.atTime))

private def occurred (name : String) (time : Tick) : Occurrence := ⟨name, time, .yes⟩

private def closed (event : α) : Record α := ⟨some event, .yes⟩

private def absent : Record α := ⟨none, .yes⟩

private def unresolved (b : Branch String) : Bool := !b.supported && !b.guard.established false

private def matter : Matter := {
  id := "Vorgang P"
  parcel := "Grundstück P"
  holder := "A"
  other := "B"
  registry := "Grundbuchamt G"
  registryCompetent := .yes
  asOf := 20
}

private def firstRight : RegisteredRight :=
  ⟨"Recht R", matter.parcel, matter.registry, occurred "R eingetragen" 5, some 2, some 1, some 2, .yes⟩

private def secondRight : RegisteredRight :=
  ⟨"Recht S", matter.parcel, matter.registry, occurred "S eingetragen" 8, some 2, some 2, some 3, .yes⟩

private def sameDivision : RankPair := ⟨"Rangpaar R und S", firstRight, secondRight, matter.asOf⟩

private def crossDivision : RankPair :=
  { sameDivision with second := { secondRight with division := some 3, entryOrderInDivision := some 1 } }

private def sameDay : RankPair := { crossDivision with second := { crossDivision.second with recordedDay := some 2 } }

private def laterAgreement : LaterAgreement := ⟨occurred "Einigung R" 12, firstRight.id, .yes⟩

private def deviation : DeviationEntry := ⟨occurred "Abweichung eingetragen" 11, sameDivision.id, .second, .yes⟩

private def ownerConsent : OwnerConsent :=
  ⟨occurred "Eigentümerzustimmung" 10, matter.id, "O", .office matter.registry, .yes, .yes⟩

private def change : RankChange := {
  matter
  retreating := firstRight.id
  advancing := secondRight.id
  kind := .landCharge
  originalRanksEstablished := .yes
  agreement := closed ⟨occurred "Rangeinigung" 9, matter.id, firstRight.id, secondRight.id, matter.holder, matter.other, .yes⟩
  entry := closed ⟨occurred "Rangänderung eingetragen" 15, matter.id, matter.registry, .entry, .yes⟩
  continuingAgreementAtCompletion := .yes
  formsComplete := .yes
  ownerConsent := closed ownerConsent
  thirdBurdens := ⟨[], .yes⟩
}

private def changeForm (mode : BindingForm) : AgreementForm :=
  ⟨occurred "Form der Rangeinigung" 10, matter.id, mode, matter.registry, matter.holder, matter.other, .yes⟩

private def unregistered : RankChange := { change with entry := absent }

private def changeProtected (file restriction : Tick) : ChangeProtection := {
  change := { unregistered with forms := [changeForm .notarized] }
  application := closed ⟨occurred "Rangantrag" file, matter.id, matter.registry, .entry, .yes⟩
  restriction := closed ⟨occurred "Verfügungsbeschränkung" restriction, matter.id, matter.holder, .yes⟩
  declarationCancelledBeforeRestriction := .no
}

private def directThird : ThirdBurden := {
  right := "Drittrecht D"
  holder := "C"
  position := .directlyOnRight
  burdenExistsForThisDisposition := .yes
  consentBeneficiary := some matter.other
  consent := absent
}

private def consentingThird : ThirdBurden :=
  { directThird with consent := closed ⟨occurred "Drittzustimmung" 11, matter.id, directThird.right, directThird.holder,
      .beneficiary matter.other, .yes⟩ }

private def thirdUnharmed : ThirdBurden := {
  directThird with
  position := .onDominantParcel "Grundstück Q"
  benefitedOwnerOfOtherParcel := .yes
  thirdRightAffected := .no
}

private def changeForDominant : RankChange := { change with kind := .other, ownerConsent := absent }

private def release : SubsequentRelease := ⟨occurred "Aufhebung" 17, matter.id, firstRight.id, .yes⟩

private def intermediate : IntermediateRight := ⟨"Recht M", matter.id, .yes⟩

private def reservationEntry : ReservationEntry :=
  ⟨occurred "Vorbehalt eingetragen" 7, matter.id, matter.registry, firstRight.id, "Grundschuld bis 60.000 EUR", .yes⟩

private def reservation : Reservation := {
  matter
  yieldingRight := firstRight.id
  extent := reservationEntry.extent
  declaration := occurred "Vorbehalt erklärt" 6
  originalEncumbrance := occurred "Grundstück mit R belastet" 7
  holderIsOwner := .yes
  declaredWithEncumbrance := .yes
  legallyDeterminateExtent := .yes
  entry := closed reservationEntry
}

private def transfer : OwnershipTransfer :=
  ⟨occurred "Eigentumsübergang" 9, matter.id, matter.parcel, matter.holder, "N", .yes, .yes⟩

private def priority : PriorityEntry :=
  ⟨occurred "Vorrang eingetragen" 15, matter.id, secondRight.id, transfer.newOwner, .successor transfer .yes, .yes, .yes⟩

private def intervening : InterveningBurden :=
  ⟨occurred "Zwischenbelastung" 12, matter.id, matter.parcel, "Recht M", .yes, .no⟩

private def limited : LimitFacts := ⟨reservation, priority, closed intervening, ⟨"Teil X", .yes, .yes⟩⟩

private def unaffected : LimitFacts := { limited with slice := ⟨"Teil Y", .yes, .no⟩ }

private def capEntry : CapEntry :=
  ⟨occurred "Höchstbetrag eingetragen" 8, firstRight.id, matter.parcel, matter.registry, 2500000, .yes⟩

private def cap : CompensationFacts := ⟨matter, firstRight.id, .yes, .yes, some 2500000, .yes, closed capEntry⟩

theorem sameRecordedDayEqual (day : Nat) : Relation.ofOrders day day = .equal := by
  have equal : compare day day = .eq := by
    change compareOfLessAndEq day day = .eq
    rw [compareOfLessAndEq, if_neg (Nat.lt_irrefl day), if_pos rfl]
  unfold Relation.ofOrders
  rw [equal]

theorem priorityOrderCases :
    (sameDivisionRule sameDivision .first).supported = true ∧
    (sameDivisionRule sameDivision .second).guard.established false = true ∧
    (differentDivisionsRule crossDivision .first).supported = true ∧
    (differentDivisionsRule sameDay .equal).supported = true ∧
    (differentDivisionsRule sameDay .first).guard.established false = true ∧
    unresolved (differentDivisionsRule { crossDivision with second := { crossDivision.second with recordedDay := none } } .first) = true ∧
    (laterAgreementRule sameDivision .first (closed laterAgreement)).supported = true ∧
    (laterAgreementRule sameDivision .second (closed laterAgreement)).guard.established false = true ∧
    (deviationRule sameDivision .second .yes (closed deviation)).supported = true ∧
    (deviationRule sameDivision .second .yes absent).guard.established false = true := by decide

theorem changeAndAgreementCases :
    (changeOptionRule change).supported = true ∧
    (changeConcurrenceRule change).supported = true ∧
    (changeConcurrenceRule unregistered).guard.established false = true ∧
    (changeConcurrenceRule { change with agreement := absent }).guard.established false = true ∧
    (completedChangeRule change).supported = true ∧
    (changeBindingRule { unregistered with forms := [changeForm .notarized] } .notarized).supported = true ∧
    (changeBindingRule { unregistered with forms := [changeForm .declaredBeforeRegistry] } .declaredBeforeRegistry).supported = true ∧
    (changeBindingRule { unregistered with forms := [changeForm .submittedToRegistry] } .submittedToRegistry).supported = true ∧
    (changeBindingRule { unregistered with forms := [changeForm .entryAuthorization] } .entryAuthorization).supported = true ∧
    unresolved (changeBindingRule { unregistered with formsComplete := .unknown } .notarized) = true := by decide

theorem changeProtectionCases :
    (changeProtectionRule (changeProtected 11 12)).supported = true ∧
    (changeProtectionRule (changeProtected 8 12)).supported = true ∧
    (changeConcurrenceRule (changeProtected 11 12).change).guard.established false = true ∧
    (changeProtectionRule (changeProtected 12 12)).guard.established false = true ∧
    (changeProtectionRule (changeProtected 8 10)).guard.established false = true ∧
    (changeProtectionRule { changeProtected 11 12 with declarationCancelledBeforeRestriction := .yes }).guard.established false = true ∧
    unresolved (changeProtectionRule { changeProtected 11 12 with application := {} }) = true := by decide

theorem ownerConsentCases :
    (ownerConsentRequiredRule { change with kind := .mortgage }).supported = true ∧
    (ownerConsentRequiredRule change).supported = true ∧
    (ownerConsentRequiredRule { change with kind := .rentCharge }).supported = true ∧
    (ownerConsentRequiredRule { change with kind := .other }).guard.established false = true ∧
    (completedChangeRule { change with kind := .other, ownerConsent := absent }).supported = true ∧
    (completedChangeRule { change with ownerConsent := absent }).guard.established false = true ∧
    (ownerConsentRecipientRule change).supported = true ∧
    (ownerConsentIrrevocableRule { change with ownerConsent := closed { ownerConsent with recipient := .participant "A" } }).supported = true ∧
    (ownerConsentRecipientRule { change with ownerConsent := closed { ownerConsent with recipient := .participant "C" } }).guard.established false = true ∧
    unresolved (ownerConsentRecipientRule { change with ownerConsent := closed { ownerConsent with recipient := .unknown } }) = true := by decide

theorem thirdConsentCases :
    (changeThirdPartyConsentRule change directThird).supported = true ∧
    (completedChangeRule { change with thirdBurdens := ⟨[directThird], .yes⟩ }).guard.established false = true ∧
    (changeThirdConsentEffectRule change consentingThird).supported = true ∧
    (completedChangeRule { change with thirdBurdens := ⟨[consentingThird], .yes⟩ }).supported = true ∧
    (changeThirdConsentExceptedRule changeForDominant thirdUnharmed).supported = true ∧
    (completedChangeRule { changeForDominant with thirdBurdens := ⟨[thirdUnharmed], .yes⟩ }).supported = true ∧
    unresolved (changeThirdPartyConsentRule changeForDominant { thirdUnharmed with thirdRightAffected := .unknown }) = true ∧
    unresolved (completedChangeRule { change with thirdBurdens := ⟨[], .no⟩ }) = true := by decide

theorem relativeChangeCases :
    (retainedRankRule change (closed release)).supported = true ∧
    (retainedRankRule change (closed { release with right := secondRight.id })).guard.established false = true ∧
    unresolved (retainedRankRule change (closed { release with effectiveLegalTransaction := .unknown })) = true ∧
    (protectedIntermediateRankRule change intermediate).supported = true ∧
    (protectedIntermediateRankRule change { intermediate with betweenBeforeChange := .no }).guard.established false = true := by decide

theorem reservationCases :
    (reservationOptionRule reservation).supported = true ∧
    unresolved (reservationOptionRule { reservation with legallyDeterminateExtent := .unknown }) = true ∧
    (reservationEntryRule reservation).supported = true ∧
    (reservationEntryRule { reservation with entry := closed { reservationEntry with atRight := secondRight.id } }).guard.established false = true ∧
    (reservationEntryRule { reservation with entry := absent }).guard.established false = true ∧
    (reservationTransferRule reservation transfer).supported = true ∧
    (reservationTransferRule reservation { transfer with effectiveTransfer := .no }).guard.established false = true ∧
    unresolved (reservationTransferRule reservation { transfer with reservationExistsAtTransfer := .unknown }) = true := by decide

theorem prioritySlicesCases :
    (limitReservedPriorityRule limited).supported = true ∧
    (unaffectedReservedPriorityRule unaffected).supported = true ∧
    (unaffectedReservedPriorityRule limited).guard.established false = true ∧
    (limitReservedPriorityRule unaffected).guard.established false = true ∧
    (limitReservedPriorityRule { limited with intervening := closed { intervening with correspondingReservation := .yes } }).guard.established false = true ∧
    (limitReservedPriorityRule { limited with intervening := closed { intervening with observation := occurred "Zeitgleich" 15 } }).guard.established false = true ∧
    unresolved (limitReservedPriorityRule { limited with slice := { limited.slice with excessHarmFromInterveningBurden := .unknown } }) = true := by decide

theorem compensationCases :
    (compensationOptionRule cap).supported = true ∧
    (compensationCapRule cap).supported = true ∧
    (compensationCapRule { cap with entry := absent }).guard.established false = true ∧
    (compensationCapRule { cap with entry := closed { capEntry with amountInEuroCents := 2000000 } }).guard.established false = true ∧
    (compensationOptionRule { cap with valueReplacementFromAuctionProceeds := .no }).guard.established false = true ∧
    unresolved (compensationOptionRule { cap with valueReplacementFromAuctionProceeds := .unknown }) = true := by decide

private def demo (id description : String) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  { id, description, findings, issues, asOf := some matter.asOf }

private def rankDemo (id description : String) (pair : RankPair) : PackageCase :=
  demo id description ([sameDivisionRule pair .first, sameDivisionRule pair .second] ++
    [Relation.first, .equal, .second].map (differentDivisionsRule pair))

private def changeDemo (id description : String) (f : RankChange) : PackageCase :=
  demo id description [changeOptionRule f, changeConcurrenceRule f, ownerConsentRequiredRule f,
    ownerConsentRecipientRule f, ownerConsentIrrevocableRule f, completedChangeRule f]

private def bindingDemo (id description : String) (f : RankChange) : PackageCase :=
  demo id description ([BindingForm.notarized, .declaredBeforeRegistry, .submittedToRegistry,
    .entryAuthorization].map (changeBindingRule f))

private def protectionDemo (id description : String) (f : ChangeProtection) : PackageCase :=
  demo id description [changeProtectionRule f, changeConcurrenceRule f.change]

private def thirdDemo (id description : String) (burden : ThirdBurden) (f : RankChange := change) : PackageCase :=
  demo id description [changeThirdPartyConsentRule f burden, changeThirdConsentExceptedRule f burden,
    changeThirdConsentEffectRule f burden, completedChangeRule { f with thirdBurdens := ⟨[burden], .yes⟩ }]

private def capDemo (id description : String) (f : CompensationFacts) : PackageCase :=
  demo id description [compensationOptionRule f, compensationCapRule f]
    ["Das Bestehen und der voraussichtliche Umfang eines Anspruchs am Versteigerungserlös werden nach ZVG gesondert beurteilt."]

def package : Package := {
  id := "land-register-rank"
  title := "Grundbuchrang, Rangänderung, Rangvorbehalt und Wertersatz (§§ 879–882 BGB)"
  cases := [
    rankDemo "GRA-ABTEILUNG-REIHENFOLGE" "Die Belastungen R und S stehen in derselben Abteilung. R steht dort in der Eintragungsfolge vor S."
      sameDivision,
    rankDemo "GRA-ABTEILUNG-GLEICHER-TAG" "R und S stehen in derselben Abteilung und tragen denselben Eintragungstag. Ihre Eintragungsfolge ist bestimmt."
      { sameDivision with second := { secondRight with recordedDay := firstRight.recordedDay } },
    rankDemo "GRA-ABTEILUNG-WIDERSPRUCH" "Zwei verschiedene Rechte derselben Abteilung sind in der Fallakte mit derselben Folgenummer bezeichnet."
      { sameDivision with second := { secondRight with entryOrderInDivision := firstRight.entryOrderInDivision } },
    rankDemo "GRA-TAG-FRUEHER" "R und S stehen in verschiedenen Abteilungen. Im Grundbuch hat R einen früheren Eintragungstag."
      crossDivision,
    rankDemo "GRA-TAG-GLEICH" "R und S stehen in verschiedenen Abteilungen. Das Grundbuch gibt für beide denselben Tag an."
      sameDay,
    rankDemo "GRA-TAG-OFFEN" "R und S stehen in verschiedenen Abteilungen. Der im Grundbuch angegebene Tag von S bleibt offen."
      { crossDivision with second := { crossDivision.second with recordedDay := none } },
    demo "GRA-EINIGUNG-SPAETER" "R ist zu t=5 eingetragen. Die nach § 873 erforderliche dingliche Einigung zu diesem Recht kommt erst zu t=12 zustande. R und S belasten das Grundstück am Bewertungszeitpunkt."
      [laterAgreementRule sameDivision .first (closed laterAgreement), sameDivisionRule sameDivision .first],
    demo "GRA-EINIGUNG-FREMD" "Die bezeichnete spätere Einigung betrifft R. Geprüft wird, ob sie den Ranganker für S betrifft."
      [laterAgreementRule sameDivision .second (closed laterAgreement)],
    demo "GRA-ABWEICHUNG-EINGETRAGEN" "S soll kraft der als zulässig vorausgesetzten Rangbestimmung vor R stehen. Dafür liegt eine passende Eintragung vor."
      [deviationRule sameDivision .second .yes (closed deviation)],
    demo "GRA-ABWEICHUNG-NICHT-EINGETRAGEN" "Die Rangbestimmung S vor R ist getroffen. Die entsprechende Eintragung fehlt nachweislich."
      [deviationRule sameDivision .second .yes absent],
    changeDemo "GRA-WECHSEL-VOLLZOGEN" "A und B erklären eine wirksame Rangeinigung. Die ältere Grundschuld tritt mit Eigentümerzustimmung und passender Eintragung im geprüften Ausschnitt zurück."
      change,
    changeDemo "GRA-WECHSEL-OHNE-EINTRAG" "Die bezeichnete Rangeinigung liegt vor. Die passende Eintragung fehlt nachweislich."
      unregistered,
    changeDemo "GRA-WECHSEL-OHNE-EINIGUNG" "Die passende Eintragung ist festgestellt. Eine wirksame Rangeinigung der beiden Rechtsinhaber fehlt nachweislich."
      { change with agreement := absent },
    bindingDemo "GRA-WECHSEL-BINDUNG-NOTAR" "Die Erklärungen zur Rangeinigung sind notariell beurkundet. Die Eintragung steht aus."
      { unregistered with forms := [changeForm .notarized] },
    bindingDemo "GRA-WECHSEL-BINDUNG-AMT" "Die dinglichen Erklärungen sind wirksam vor dem zuständigen Grundbuchamt abgegeben. Die Eintragung steht aus."
      { unregistered with forms := [changeForm .declaredBeforeRegistry] },
    bindingDemo "GRA-WECHSEL-BINDUNG-EINGEREICHT" "Die dinglichen Erklärungen sind beim zuständigen Amt vollständig eingereicht. Die Eintragung steht aus."
      { unregistered with forms := [changeForm .submittedToRegistry] },
    bindingDemo "GRA-WECHSEL-BINDUNG-BEWILLIGUNG" "A überlässt B die für genau diese Rangänderung GBO-gemäße Bewilligung. Die dingliche Einigung liegt bei ausstehender Eintragung vor."
      { unregistered with forms := [changeForm .entryAuthorization] },
    bindingDemo "GRA-WECHSEL-BINDUNG-OFFEN" "Die Einigung ist belegt. Ein etwaiger Formnachweis zur Bindung steht offen."
      { unregistered with formsComplete := .unknown },
    protectionDemo "GRA-WECHSEL-878" "Die Rangeinigung bindet zu t=10. Der passende Antrag ist zu t=11 gestellt, die Verfügungsbeschränkung tritt zu t=12 ein. Die Rangänderung ist noch nicht eingetragen."
      (changeProtected 11 12),
    protectionDemo "GRA-WECHSEL-878-ANTRAG-ZUERST" "Wirksamer Antrag zu t=8, Bindung zu t=10 und Verfügungsbeschränkung zu t=12."
      (changeProtected 8 12),
    protectionDemo "GRA-WECHSEL-878-GLEICHZEITIG" "Bindung zu t=10. Der Antrag und die Verfügungsbeschränkung fallen auf denselben Zeitpunkt t=12."
      (changeProtected 12 12),
    protectionDemo "GRA-WECHSEL-878-ANTRAG-OFFEN" "Bindung und Beschränkung sind festgestellt. Ob ein wirksamer Antrag bereits gestellt war, bleibt offen."
      { changeProtected 11 12 with application := {} },
    changeDemo "GRA-EIGENTUEMER-HYPOTHEK" "Eine Hypothek soll zurücktreten. Der Eigentümer hat seine Zustimmung gegenüber dem Grundbuchamt erklärt."
      { change with kind := .mortgage },
    changeDemo "GRA-EIGENTUEMER-RENTE" "Eine Rentenschuld soll zurücktreten. Der Eigentümer hat seine Zustimmung einem der Beteiligten gegenüber erklärt."
      { change with kind := .rentCharge, ownerConsent := closed { ownerConsent with recipient := .participant "B" } },
    changeDemo "GRA-EIGENTUEMER-ANDERES-RECHT" "Ein Recht außerhalb der drei in § 880 Abs. 2 Satz 2 bezeichneten Arten soll zurücktreten. Der Eigentümer hat ausdrücklich keine Zustimmung abgegeben."
      { change with kind := .other, ownerConsent := absent },
    changeDemo "GRA-EIGENTUEMER-FEHLT" "Die zurücktretende Grundschuld ist bestimmt. Der Eigentümer hat nachweislich keine Zustimmung abgegeben."
      { change with ownerConsent := absent },
    changeDemo "GRA-EIGENTUEMER-EMPFAENGER-FALSCH" "Der Grundstückseigentümer hat seine Zustimmung allein gegenüber C erklärt. C ist am Rangwechsel nachweislich nicht beteiligt."
      { change with ownerConsent := closed { ownerConsent with recipient := .participant "C" } },
    changeDemo "GRA-EIGENTUEMER-EMPFAENGER-OFFEN" "Der Grundstückseigentümer erklärt die Zustimmung. Der rechtlich maßgebliche Empfänger bleibt offen."
      { change with ownerConsent := closed { ownerConsent with recipient := .unknown } },
    thirdDemo "GRA-DRITTRECHT-FEHLT" "D belastet die zurücktretende Grundschuld unmittelbar. Der Grundstückseigentümer stimmt zu. Die erforderliche Drittzustimmung fehlt."
      directThird,
    thirdDemo "GRA-DRITTRECHT-ZUGESTIMMT" "D belastet die zurücktretende Grundschuld unmittelbar. C stimmt gegenüber dem durch die Zustimmung Begünstigten wirksam zu."
      consentingThird,
    thirdDemo "GRA-DRITTRECHT-UNBERUEHRT" "Die zurücktretende Dienstbarkeit steht dem jeweiligen Eigentümer des herrschenden Grundstücks Q zu. Cs Recht an Q bleibt unberührt."
      thirdUnharmed changeForDominant,
    thirdDemo "GRA-DRITTRECHT-BETROFFENHEIT-OFFEN" "Ob Cs Recht am herrschenden Grundstück Q vom Rangwechsel berührt wird, bleibt offen."
      { thirdUnharmed with thirdRightAffected := .unknown } changeForDominant,
    demo "GRA-RANG-BLEIBT" "Nach vollzogenem Rangwechsel wird R zu t=17 durch ein wirksames Rechtsgeschäft aufgehoben. S behält seinen eingeräumten Rang."
      [retainedRankRule change (closed release)],
    demo "GRA-RANG-FREMDER-WEGFALL" "Der belegte spätere Aufhebungsvorgang betrifft S. Gefragt ist die Folge eines Wegfalls des zurückgetretenen Rechts R."
      [retainedRankRule change (closed { release with right := secondRight.id })],
    demo "GRA-ZWISCHENRANG" "Recht M lag unmittelbar vor dem Vollzug im Rang zwischen R und S."
      [protectedIntermediateRankRule change intermediate],
    demo "GRA-ZWISCHENRANG-FEHLT" "Recht M lag nach den festgestellten Rangverhältnissen nicht zwischen R und S."
      [protectedIntermediateRankRule change { intermediate with betweenBeforeChange := .no }],
    demo "GRA-VORBEHALT" "A behält sich bei der Grundstücksbelastung mit R eine Grundschuld bis zur rechtlich bestimmten Höhe vor. Die Eintragung des Vorbehalts steht bei R."
      [reservationOptionRule reservation, reservationEntryRule reservation],
    demo "GRA-VORBEHALT-UMFANG-OFFEN" "Es bleibt offen, ob das künftig einzutragende Recht dem Umfang nach rechtlich bestimmt wurde."
      [reservationOptionRule { reservation with legallyDeterminateExtent := .unknown }],
    demo "GRA-VORBEHALT-FAKULTATIV-OHNE-EINTRAGUNG" "Der inhaltlich bestimmte Vorbehalt ist erklärt. Eine Eintragung fehlt nachweislich."
      [reservationOptionRule reservation, reservationEntryRule { reservation with entry := absent }],
    demo "GRA-VORBEHALT-FALSCHE-STELLE" "Nur beim künftigen Recht S ist ein Vorbehalt dokumentiert. Zurücktreten soll R."
      [reservationEntryRule { reservation with entry := closed { reservationEntry with atRight := secondRight.id } }],
    demo "GRA-VORBEHALT-ERWERBER" "Der Rangvorbehalt besteht bei R, als das Eigentum am Grundstück wirksam auf N übergeht."
      [reservationTransferRule reservation transfer],
    demo "GRA-VORBEHALT-KAUF-ALLEIN" "Ein Verkauf ist vereinbart, Eigentum ging nach der ausdrücklichen Prämisse noch nicht auf N über."
      [reservationTransferRule reservation { transfer with effectiveTransfer := .no }],
    demo "GRA-VORBEHALT-TEILUMFANG" "Nach Entstehung des Vorbehalts und vor Eintragung des Vorrangs entsteht Recht M ohne entsprechenden Vorbehalt. M bewirkt eine Mehrbeeinträchtigung im Teil X, im Teil Y ist sie ausdrücklich ausgeschlossen."
      [limitReservedPriorityRule limited, unaffectedReservedPriorityRule unaffected],
    demo "GRA-VORBEHALT-ZWISCHENRECHT-GEDECKT" "Das zwischeneingetragene Recht M enthält einen entsprechenden Rangvorbehalt."
      [limitReservedPriorityRule { limited with intervening := closed { intervening with correspondingReservation := .yes } }],
    demo "GRA-VORBEHALT-ZWISCHENRECHT-ZEITGLEICH" "Recht M entsteht erst im selben dokumentierten Zeitpunkt, in dem das bevorrechtigte Recht eingetragen wird."
      [limitReservedPriorityRule { limited with intervening := closed { intervening with observation := occurred "Zeitgleich" 15 } }],
    demo "GRA-VORBEHALT-MEHRBEEINTRAECHTIGUNG-OFFEN" "Die Zwischenbelastung und ihre Zeiten sind belegt. Ob sie eine Mehrbeeinträchtigung für Teil X verursacht, ist offen."
      [limitReservedPriorityRule { limited with slice := { limited.slice with excessHarmFromInterveningBurden := .unknown } }],
    capDemo "GRA-WERTERSATZ" "Die gesetzliche ZVG-Ersatzfähigkeit des Rechts bei Erlöschen durch Zuschlag ist festgestellt. Genau der auf 25.000 EUR bestimmte Höchstbetrag ist beim bezeichneten Recht eingetragen."
      cap,
    capDemo "GRA-WERTERSATZ-EINTRAG-FEHLT" "Der Höchstbetrag ist für das ersatzfähige Recht bestimmt. Die entsprechende Eintragung fehlt nachweislich."
      { cap with entry := absent },
    capDemo "GRA-WERTERSATZ-EINTRAG-ANDERER-BETRAG" "Der festgelegte Höchstbetrag beträgt 25.000 EUR. Allein eine Eintragung von 20.000 EUR ist festgestellt."
      { cap with entry := closed { capEntry with amountInEuroCents := 2000000 } },
    capDemo "GRA-WERTERSATZ-ZVG-OFFEN" "Ob ZVG-Vorschriften dem Berechtigten bei Erlöschen durch Zuschlag einen Ersatz des Werts aus dem Erlös zuweisen, bleibt offen."
      { cap with valueReplacementFromAuctionProceeds := .unknown }]
}

end GermanLegalLean.BGB.LandRegisterRank
