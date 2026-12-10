import GermanLegalLean.Statutes.BGB.TestamentaryExecutorDuties

namespace GermanLegalLean.BGB.TestamentaryExecutorCommitments

open EstatePartition (Scope)
open InheritanceAcceptance (Observed)
open TestamentaryExecutorAssumption (AppointmentRef)
open TestamentaryExecutorDuties (Administration AssetDisposition DispositionBasis EstateAsset LastDisposition OfficeState)

abbrev necessarySource := "bgb.2206.1.1.commitments-necessary-for-proper-estate-administration"
abbrev dispositionSource := "bgb.2206.1.2.commitment-to-an-authorized-disposition"
abbrev consentSource := "bgb.2206.2.1.heir-must-consent-to-these-estate-commitments"
abbrev liabilitySource := "bgb.2206.2.1.heir-may-still-invoke-liability-limitation"
abbrev extensionSource := "bgb.2207.1.testator-may-remove-restrictions-on-entering-commitments"
abbrev giftSource := "bgb.2207.2.gift-promises-remain-subject-to-section-2205"
abbrev restrictionSource := "bgb.2208.1.1.testator-may-withhold-specified-executor-powers"
abbrev itemsSource := "bgb.2208.1.2.possession-and-disposition-confined-to-managed-estate-items"
abbrev demandSource := "bgb.2208.2.1.executor-may-demand-implementation-from-heir"

private def fact (label : String) (value : Evidence) (refs : List String) : Guard := .fact label value refs
private def gap (label : String) (refs : List String) : Guard := fact label .unknown refs

private def emit (id subject outcome : String) (refs : List String) (test : Guard)
    (o : OfficeState) : Branch String :=
  ⟨id,refs,subject,outcome,test,if test.established then some o.atTime else none⟩

inductive Power where
  | implementDisposition | partition | administer | takePossession | dispose | enterCommitment
  deriving BEq, Repr

structure TestamentaryRestriction where
  office : AppointmentRef
  power : Power
  act : String
  testatorWithheldThisPower : Evidence := .unknown
  deriving Repr

def TestamentaryRestriction.applies (r : TestamentaryRestriction) (o : OfficeState)
    (power : Power) (act : String) : Guard :=
  let refs := [restrictionSource]
  if r.office != o.ref || r.power != power || r.act != act || act.isEmpty then
    gap "Testamentarische Beschränkung betrifft genau dieses Amt und die konkret geprüfte Befugnis" refs
  else .all [o.operative refs,
    fact "Nach dem ausgelegten Erblasserwillen steht die bezeichnete Befugnis in diesem Umfang nicht zu"
      r.testatorWithheldThisPower refs]

def TestamentaryRestriction.finding (r : TestamentaryRestriction) (o : OfficeState)
    (power : Power) (act : String) : Branch String :=
  emit "2208-testator-withholds-the-specified-power" act
    "Der Erblasserwille schließt die bezeichnete Befugnis des Testamentsvollstreckers in diesem Umfang aus."
    [restrictionSource] (r.applies o power act) o

inductive PromiseKind where
  | noGiftPromise
  | giftPromise (moralDuty propriety : Evidence)
  | unknown | disputed
  deriving Repr

def PromiseKind.allows (k : PromiseKind) : Guard :=
  let refs := [giftSource]
  match k with
  | .noGiftPromise => .top
  | .giftPromise moral propriety => (DispositionBasis.gratuitous moral propriety).allows
  | .unknown => gap "Die rechtliche Einordnung als Schenkungsversprechen und die anwendbaren Grenzen sind geprüft" refs
  | .disputed => fact "Die rechtliche Einordnung des Versprechens ist streitig" .disputed refs

structure EstateCommitment where
  office : AppointmentRef
  id : String
  creditor : String
  undertakenForThisEstate : Evidence := .unknown
  kind : PromiseKind := .unknown
  deriving Repr

def EstateCommitment.bound (d : EstateCommitment) (o : OfficeState) (refs : List String) : Guard :=
  if d.office != o.ref then gap "Verbindlichkeit betrifft genau dieses Amt und diesen Nachlass" refs
  else .all [o.operative refs,
    .check "Konkrete Verbindlichkeit und andere Vertragspartei sind bestimmt" (!d.id.isEmpty && !d.creditor.isEmpty),
    fact "Die bezeichnete Verbindlichkeit soll für gerade diesen Nachlass eingegangen werden"
      d.undertakenForThisEstate refs]

inductive DispositionLink where
  | linked (commitment : String) (disposition : AssetDisposition) (obligesThisExactDisposition : Evidence)
  | noneVerified | unknown | disputed
  deriving Repr

structure Enlargement where
  office : AppointmentRef
  direction : String
  commitment : String
  dispensesWithOrdinaryLimitsForThisUndertaking : Evidence := .unknown
  deriving Repr

inductive EnlargedPowers where
  | directed (record : Enlargement)
  | noneVerified | unknown | disputed
  deriving Repr

def EnlargedPowers.covers (e : EnlargedPowers) (d : EstateCommitment) (o : OfficeState) : Guard :=
  let refs := [extensionSource]
  match e with
  | .directed r =>
    if r.office != o.ref || r.commitment != d.id || r.direction.isEmpty then
      gap "Erblasseranordnung ist gerade diesem Amt und der konkret geprüften Verbindlichkeit zugeordnet" refs
    else fact "Eine wirksame Anordnung des Erblassers erweitert die Befugnis zur Eingehung dieser Nachlassverbindlichkeit"
      r.dispensesWithOrdinaryLimitsForThisUndertaking refs
  | .noneVerified => .bottom
  | .unknown => gap "Eine erweiternde Erblasseranordnung für die geprüfte Verbindlichkeit ist geklärt" refs
  | .disputed => fact "Auslegung oder Wirksamkeit der erweiternden Anordnung ist streitig" .disputed refs

structure CommitmentReview where
  debt : EstateCommitment
  administration : Administration
  administrationPurpose : Scope
  necessaryForProperAdministration : Evidence := .unknown
  linkedDisposal : DispositionLink := .unknown
  enlarged : EnlargedPowers := .unknown
  testamentaryRestriction : TestamentaryRestriction
  deriving Repr

private def coversScope (outer inner : Scope) : Bool :=
  match outer,inner with
  | .entireEstate,_ => true
  | .asset a,.asset b => a == b && !b.isEmpty
  | .asset _,.entireEstate => false

def CommitmentReview.base (p : CommitmentReview) (o : OfficeState) (refs : List String) : Guard := .all [
  p.debt.bound o refs,p.debt.kind.allows,
  .deny (p.testamentaryRestriction.applies o .enterCommitment p.debt.id)]

def CommitmentReview.byAdministration (p : CommitmentReview) (o : OfficeState) : Guard :=
  let refs := [necessarySource]
  .all [p.base o refs,p.administration.duty o,
    .check "Der Zweck der Verbindlichkeit liegt im übertragenen Verwaltungsumfang"
      (!p.administrationPurpose.subject.isEmpty && coversScope p.administration.scope p.administrationPurpose),
    fact "Gerade diese Verbindlichkeit ist zur ordnungsmäßigen Verwaltung im geprüften Umfang erforderlich"
      p.necessaryForProperAdministration refs]

def CommitmentReview.byDisposal (p : CommitmentReview) (o : OfficeState) : Guard :=
  let refs := [dispositionSource]
  .all [p.base o refs,
    match p.linkedDisposal with
    | .linked commitment disposition nexus =>
      if commitment != p.debt.id then
        gap "Die Verknüpfung betrifft gerade die konkret geprüfte Schuld und Verfügung" refs
      else .all [disposition.authorized p.administration o,
        fact "Die Verpflichtung soll zu genau der bezeichneten zulässigen Verfügung eingegangen werden" nexus refs]
    | .noneVerified => .bottom
    | .unknown => gap "Eine konkrete Verfügung, zu der die Verbindlichkeit verpflichtet, ist festgestellt" refs
    | .disputed => fact "Rechtlicher Zusammenhang mit einer zulässigen Verfügung ist streitig" .disputed refs]

def CommitmentReview.byEnlargement (p : CommitmentReview) (o : OfficeState) : Guard := .all [
  p.base o [extensionSource,giftSource],p.enlarged.covers p.debt o]

def CommitmentReview.mayEnter (p : CommitmentReview) (o : OfficeState) : Guard :=
  .any [p.byAdministration o,p.byDisposal o,p.byEnlargement o]

def CommitmentReview.findings (p : CommitmentReview) (o : OfficeState) : List (Branch String) :=
  [emit "2206-necessary-estate-commitment-authorized" p.debt.id
    "Der Testamentsvollstrecker darf diese zur ordnungsmäßigen Verwaltung erforderliche Verbindlichkeit eingehen."
    [necessarySource] (p.byAdministration o) o,
   emit "2206-commitment-to-permitted-estate-disposition-authorized" p.debt.id
    "Der Testamentsvollstrecker darf die Verbindlichkeit zu der zulässigen Verfügung über den Nachlassgegenstand eingehen."
    [dispositionSource] (p.byDisposal o) o,
   emit "2207-testator-directed-expanded-powers" p.debt.id
    "Die Anordnung des Erblassers erweitert die Befugnis zur Eingehung von Nachlassverbindlichkeiten im geprüften Umfang."
    [extensionSource] (.all [p.debt.bound o [extensionSource],p.enlarged.covers p.debt o]) o,
   emit "2207-expanded-authority-supports-estate-commitment" p.debt.id
    "Die Anordnung des Erblassers erlaubt die bezeichnete Nachlassverbindlichkeit unter den fortgeltenden Grenzen für Schenkungsversprechen."
    [extensionSource,giftSource] (p.byEnlargement o) o,
   p.testamentaryRestriction.finding o .enterCommitment p.debt.id]

structure HeirConsent where
  office : AppointmentRef
  commitment : String
  heir : String
  heirOfThisEstateAtAct : Evidence := .unknown
  mayInvokeSpecificEstateLiabilityLimit : Evidence := .unknown
  deriving Repr

def HeirConsent.required (h : HeirConsent) (p : CommitmentReview) (o : OfficeState) : Guard :=
  let refs := [consentSource]
  if h.office != o.ref || h.commitment != p.debt.id then
    gap "Betroffener Erbe, konkretes Amt und beabsichtigte Verbindlichkeit sind zugeordnet" refs
  else .all [
    .check "Die Person, deren Einwilligung in Betracht kommt, ist bestimmt"
      (!h.heir.isEmpty && h.heir != o.context.will.testator),
    fact "Diese Person ist im maßgeblichen Zeitpunkt Erbe desselben Nachlasses" h.heirOfThisEstateAtAct refs,
    .any [p.byAdministration o,p.byDisposal o]]

def HeirConsent.defencePreserved (h : HeirConsent) (p : CommitmentReview) (o : OfficeState) : Guard :=
  .all [h.required p o,
    fact "Der bezeichnete Erbe ist zur Geltendmachung der konkreten Haftungsbeschränkung für Nachlassverbindlichkeiten berechtigt"
      h.mayInvokeSpecificEstateLiabilityLimit [liabilitySource]]

def HeirConsent.findings (h : HeirConsent) (p : CommitmentReview) (o : OfficeState) : List (Branch String) :=
  [emit "2206-heir-must-consent-to-the-particular-estate-commitment" h.heir
    "Der Erbe ist zur Einwilligung in die Eingehung dieser Verbindlichkeit verpflichtet." [consentSource] (h.required p o) o,
   emit "2206-heir-may-assert-the-available-liability-limitation" h.heir
    "Der Erbe kann die festgestellte Haftungsbeschränkung auch bei bestehender Einwilligungspflicht geltend machen."
    [liabilitySource] (h.defencePreserved p o) o]

structure ItemLimitedAdministration where
  office : AppointmentRef
  items : List String
  listCoversTheEntireManagementMandate : Evidence := .unknown
  deriving Repr

def ItemLimitedAdministration.excludes (a : ItemLimitedAdministration) (v : EstateAsset)
    (o : OfficeState) : Guard :=
  let refs := [itemsSource]
  if a.office != o.ref || v.office != o.ref then
    gap "Gegenstand und beschränkter Verwaltungsauftrag sind genau diesem Amt zugeordnet" refs
  else .all [o.operative refs,
    .check "Der geprüfte Nachlassgegenstand ist bestimmt" !v.id.isEmpty,
    fact "Der geprüfte Gegenstand gehört zum konkreten Nachlass"
      v.belongsToEstateAtReviewedTime refs,
    match a.listCoversTheEntireManagementMandate with
    | .yes => .all [
      fact "Der Verwaltungsauftrag für einzelne Nachlassgegenstände ist vollständig erfasst" .yes refs,
      .check "Die einzeln übertragenen Gegenstände sind bestimmt und unterscheidbar"
        (!a.items.isEmpty && a.items.all (!·.isEmpty) && a.items.eraseDups.length == a.items.length),
      .check "Der geprüfte Gegenstand liegt außerhalb der abschließend übertragenen Verwaltung"
        (!a.items.contains v.id)]
    | .disputed => fact "Der abschließende Umfang der übertragenen Gegenstände ist streitig" .disputed refs
    | .no | .unknown => gap "Vollständiger Umfang der auf einzelne Gegenstände beschränkten Verwaltung" refs]

def ItemLimitedAdministration.finding (a : ItemLimitedAdministration) (v : EstateAsset)
    (o : OfficeState) : Branch String :=
  emit "2208-asset-outside-possession-and-disposal-powers" v.id
    "Besitzergreifung und Verfügung nach § 2205 Satz 2 erstrecken sich nicht auf diesen Nachlassgegenstand."
    [itemsSource] (a.excludes v o) o

structure ImplementationRequest where
  disposition : LastDisposition
  heir : String
  heirResponsibleForThisDisposition : Evidence := .unknown
  contraryTestamentaryIntent : Evidence := .unknown
  deriving Repr

def ImplementationRequest.mayDemand (r : ImplementationRequest) (o : OfficeState) : Guard :=
  let refs := [demandSource]
  let d := r.disposition
  if d.office != o.ref then gap "Das Ausführungsverlangen betrifft eine Verfügung in genau diesem Amtszusammenhang" refs
  else .all [o.operative refs,
    .check "Die letztwillige Verfügung und der betroffene Erbe sind bestimmt"
      (!d.instrument.isEmpty && !d.clause.isEmpty && !r.heir.isEmpty && r.heir != o.context.will.testator),
    fact "Die konkret bezeichnete letztwillige Verfügung ist wirksam" d.legallyOperativeInThisEstate refs,
    .deny (fact "Die eigene Ausführung dieser Verfügung obliegt dem Testamentsvollstrecker"
      d.assignedToThisExecutorsImplementation refs),
    fact "Der bezeichnete Erbe ist rechtlich für die Ausführung dieser Verfügung zuständig"
      r.heirResponsibleForThisDisposition refs,
    .deny (fact "Der Wille des Erblassers steht einem solchen Verlangen des Testamentsvollstreckers entgegen"
      r.contraryTestamentaryIntent refs)]

def ImplementationRequest.finding (r : ImplementationRequest) (o : OfficeState) : Branch String :=
  emit "2208-executor-may-demand-the-heirs-implementation" r.disposition.clause
    "Der Testamentsvollstrecker kann von dem bezeichneten Erben die Ausführung der Verfügung verlangen."
    [demandSource] (r.mayDemand o) o

namespace Examples

private def office (id : String) : OfficeState :=
  let c : TestamentaryExecutorAppointment.Context :=
    ⟨⟨⟨id,"",91,.yes⟩,"Testament L52","Yasemin",Observed.at 11⟩,
      "Nachlass V82","Vollstreckungsanordnung",23,Observed.at 23,.yes,"Nachlassgericht Odenwald",.yes⟩
  ⟨c,⟨c.key,"Gero","Ernennung N17",Observed.at 36,.yes⟩,67,.yes⟩

private def estateAsset (o : OfficeState) (id := "Halle H88") : EstateAsset :=
  ⟨o.ref,id,.yes,.yes⟩

private def review (o : OfficeState) : CommitmentReview :=
  let d : EstateCommitment := ⟨o.ref,"Verbindlichkeit V37","Werkstatt Erik",.yes,.noGiftPromise⟩
  ⟨d,⟨o.ref,.entireEstate,.yes⟩,.asset "Halle H88",.yes,.noneVerified,.noneVerified,
    ⟨o.ref,.enterCommitment,d.id,.no⟩⟩

private def linked (o : OfficeState) : CommitmentReview :=
  let p := review o
  let d : AssetDisposition := ⟨estateAsset o,"Übereignung U67",.forValue,.no⟩
  {p with necessaryForProperAdministration := .no,linkedDisposal := .linked p.debt.id d .yes}

private def expanded (o : OfficeState) : CommitmentReview :=
  let p := review o
  let r : Enlargement := ⟨o.ref,"Erweiternde Anordnung A35",p.debt.id,.yes⟩
  {p with necessaryForProperAdministration := .no,enlarged := .directed r}

private def consent (p : CommitmentReview) (o : OfficeState) : HeirConsent :=
  ⟨o.ref,p.debt.id,"Fatma",.yes,.yes⟩

private def limited (o : OfficeState) : ItemLimitedAdministration :=
  ⟨o.ref,["Inventar I52","Gartengerät G88"],.yes⟩

private def demand (o : OfficeState) : ImplementationRequest :=
  ⟨⟨o.ref,"Testament T32","Zuwendung Familienmappe",.yes,.no⟩,"Bilal",.yes,.no⟩

private def openQuestion (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem ordinary_administration_requires_the_concrete_estate_debt_to_be_necessary_in_scope :
    let o := office "necessary"
    let p := review o
    let sameAsset := {p with administration := {p.administration with scope := .asset "Halle H88"}}
    let wider := {sameAsset with administrationPurpose := .entireEstate}
    let personalDebt := {p with debt := {p.debt with undertakenForThisEstate := .no}}
    (p.byAdministration o).established &&
    (p.mayEnter o).established &&
    (sameAsset.byAdministration o).established &&
    (wider.mayEnter o).established false &&
    (personalDebt.mayEnter o).established false &&
    ({p with necessaryForProperAdministration := .no}.mayEnter o).established false &&
    openQuestion ({p with necessaryForProperAdministration := .unknown}.mayEnter o) := by decide

theorem an_obligation_to_make_the_authorized_disposition_has_its_own_legal_basis :
    let o := office "disposal"
    let p := linked o
    let d : AssetDisposition := ⟨estateAsset o,"Übereignung U67",.forValue,.yes⟩
    let barred := {p with linkedDisposal := .linked p.debt.id d .yes}
    let wrongDebt := {p with linkedDisposal := .linked "Andere Schuld" {d with restrictedByTestament := .no} .yes}
    (p.byDisposal o).established &&
    (p.byAdministration o).established false &&
    (p.mayEnter o).established &&
    (barred.mayEnter o).established false &&
    openQuestion (wrongDebt.mayEnter o) := by decide

theorem the_heirs_consent_duty_and_the_preserved_defence_have_separate_requirements :
    let o := office "consent"
    let p := review o
    let h := consent p o
    let noDefence := {h with mayInvokeSpecificEstateLiabilityLimit := .no}
    let unclear := {h with mayInvokeSpecificEstateLiabilityLimit := .unknown}
    let notHeir := {h with heirOfThisEstateAtAct := .no}
    (h.required p o).established &&
    (h.defencePreserved p o).established &&
    (noDefence.required p o).established &&
    (noDefence.defencePreserved p o).established false &&
    (unclear.required p o).established &&
    openQuestion (unclear.defencePreserved p o) &&
    (notHeir.required p o).established false &&
    (p.mayEnter o).established &&
    (h.required (linked o) o).established := by decide

theorem a_testamentary_enlargement_preserves_the_two_alternative_limits_on_a_gift_promise :
    let o := office "enlargement"
    let p := expanded o
    let promise := fun moral propriety => {p with debt.kind := .giftPromise moral propriety}
    (p.byAdministration o).established false &&
    (p.byDisposal o).established false &&
    (p.byEnlargement o).established &&
    ((promise .yes .no).mayEnter o).established &&
    ((promise .no .yes).mayEnter o).established &&
    ((promise .no .no).mayEnter o).established false &&
    openQuestion ((promise .no .unknown).mayEnter o) := by decide

theorem the_testators_exclusion_is_bound_to_the_power_act_and_managed_assets :
    let o := office "restriction"
    let p := review o
    let restricted := {p with testamentaryRestriction.testatorWithheldThisPower := .yes}
    let mismatched := {p with testamentaryRestriction.act := "Andere Verbindlichkeit"}
    let items := limited o
    (restricted.testamentaryRestriction.applies o .enterCommitment p.debt.id).established &&
    (restricted.mayEnter o).established false &&
    openQuestion (mismatched.mayEnter o) &&
    (items.excludes (estateAsset o) o).established &&
    (items.excludes (estateAsset o "Inventar I52") o).established false &&
    (items.excludes (estateAsset o "Gartengerät G88") o).established false &&
    openQuestion ({items with listCoversTheEntireManagementMandate := .no}.excludes (estateAsset o) o) &&
    openQuestion ({items with items := [],listCoversTheEntireManagementMandate := .unknown}.excludes (estateAsset o) o) := by decide

theorem the_executor_may_demand_implementation_when_the_valid_disposition_is_assigned_to_the_heir :
    let o := office "implementation"
    let r := demand o
    let assignedToExecutor := {r with disposition.assignedToThisExecutorsImplementation := .yes}
    let invalid := {r with disposition.legallyOperativeInThisEstate := .no}
    let contrary := {r with contraryTestamentaryIntent := .yes}
    (r.mayDemand o).established &&
    (assignedToExecutor.mayDemand o).established false &&
    (invalid.mayDemand o).established false &&
    (contrary.mayDemand o).established false &&
    openQuestion ({r with contraryTestamentaryIntent := .unknown}.mayDemand o) &&
    ({r with heirResponsibleForThisDisposition := .no}.mayDemand o).established false := by decide

private def showCase (o : OfficeState) (description : String) (findings : List (Branch String)) : PackageCase :=
  ({o.context.will.review with description} : TestamentaryDesignations.Evaluation).toCase findings
    ["Die rechtlichen Befunde betreffen dieselbe Ernennung, denselben Nachlass und den konkreten Handlungszeitpunkt."]

private def debtCase (o : OfficeState) (description : String) (p : CommitmentReview) : PackageCase :=
  showCase o description (p.findings o ++ (consent p o).findings p o)

def cases : List PackageCase := [
  (let o := office "TV2206-erforderliche-nachlassverbindlichkeit"
   debtCase o "Die bezeichnete Verbindlichkeit ist zur nötigen Instandsetzung der im Verwaltungsauftrag erfassten Halle erforderlich."
     (review o)),
  (let o := office "TV2206-verbindlichkeit-ausserhalb-des-verwaltungsumfangs"
   let p := {review o with administration.scope := .asset "Inventar I52"}
   debtCase o "Die Verwaltung ist auf das Inventar beschränkt. Die geplante Verbindlichkeit dient der Instandsetzung der Halle." p),
  (let o := office "TV2206-schuld-fuer-zulaessige-verfuegung"
   debtCase o "Die Verbindlichkeit ist auf die Übereignung der Halle gerichtet. Die Befugnis zu genau dieser Verfügung ist belegt."
     (linked o)),
  (let o := office "TV2206-schuld-fuer-untersagte-verfuegung"
   let p := linked o
   let d : AssetDisposition := ⟨estateAsset o,"Übereignung U67",.forValue,.yes⟩
   debtCase o "Die geplante Verbindlichkeit verpflichtet zur Übereignung der Halle. Diese Verfügung ist durch die Erblasseranordnung ausgeschlossen."
     {p with linkedDisposal := .linked p.debt.id d .yes}),
  (let o := office "TV2206-einwilligung-und-haftungsbeschraenkung"
   let p := review o
   debtCase o "Der Erbe ist zur Einwilligung in die erforderliche Schuld verpflichtet. Für ihn sind die Voraussetzungen einer Haftungsbeschränkung gesondert festgestellt." p),
  (let o := office "TV2207-erweiterte-ermaechtigung"
   debtCase o "Die wirksame Anordnung des Erblassers hebt die gesetzlichen Grenzen für die bezeichnete Nachlassverbindlichkeit auf."
     (expanded o)),
  (let o := office "TV2207-schenkungsversprechen-trotz-erweiterung-unzulaessig"
   debtCase o "Die wirksame Erweiterung ist belegt. Für das konkret beabsichtigte Schenkungsversprechen fehlen die gesetzlichen Ausnahmegründe."
     {expanded o with debt.kind := .giftPromise .no .no}),
  (let o := office "TV2207-schenkungsversprechen-aus-sittlicher-pflicht"
   debtCase o "Das Schenkungsversprechen entspricht im konkret geprüften Umfang einer sittlichen Pflicht."
     {expanded o with debt.kind := .giftPromise .yes .no}),
  (let o := office "TV2208-erblasser-schliesst-nachlassverbindlichkeit-aus"
   let p := {review o with testamentaryRestriction.testatorWithheldThisPower := .yes}
   debtCase o "Die wirksame Testamentsanordnung nimmt das Eingehen genau dieser Verbindlichkeit vom Amtsumfang aus." p),
  (let o := office "TV2208-halle-ausserhalb-der-gegenstandsbezogenen-verwaltung"
   showCase o "Das Inventar und das Gartengerät sind die einzigen verwalteten Gegenstände. Geprüft werden Besitz und Verfügung über die Halle."
     [(limited o).finding (estateAsset o) o]),
  (let o := office "TV2208-liste-der-verwalteten-gegenstaende-unvollstaendig"
   let a := {limited o with listCoversTheEntireManagementMandate := .no}
   showCase o "Die Akte nennt Inventar und Gartengerät und ist zur gegenstandsbezogenen Verwaltung unvollständig. Die Zuordnung der Halle bleibt offen."
     [a.finding (estateAsset o) o]),
  (let o := office "TV2208-ausfuehrungsverlangen-an-erben"
   showCase o "Die Ausführung der wirksamen Verfügung ist dem Erben zugewiesen. Der Erblasserwille lässt ein Ausführungsverlangen zu."
     [(demand o).finding o]),
  (let o := office "TV2208-entgegenstehender-wille-zum-ausfuehrungsverlangen"
   let r := {demand o with contraryTestamentaryIntent := .yes}
   showCase o "Die Ausführung obliegt dem Erben. Der Erblasserwille schließt ein Ausführungsverlangen des Testamentsvollstreckers für diese Verfügung aus."
     [r.finding o])]

end Examples

def package : Package :=
  ⟨"testamentary-executor-commitments","Nachlassverbindlichkeiten und testamentarische Grenzen des Amts (§§ 2206–2208 BGB)",
    Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryExecutorCommitments
