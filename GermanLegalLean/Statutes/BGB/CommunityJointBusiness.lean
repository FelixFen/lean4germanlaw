import GermanLegalLean.Statutes.BGB.CommunityJointApproval
import GermanLegalLean.Statutes.BGB.CommunitySoleExceptionalPowers
import GermanLegalLean.Statutes.BGB.CommunitySoleDuties

namespace GermanLegalLean.BGB.CommunityJointBusiness

open FamilySupport CommunityJointManagement CommunitySoleExceptionalPowers MarriageContractEffects

open CommunitySoleDuties (EnrichmentReview)
open KinshipAndParentage (Event)

abbrev dispensationSource := "bgb.1456.1.1.no-separate-consent-for-independent-business-affairs"
abbrev addressSource := "bgb.1456.1.2.address-business-unilateral-act-to-operating-spouse"
abbrev acquiescenceSource := "bgb.1456.2.1.knowledge-and-no-objection-equivalent-to-consent"
abbrev oppositionSource := "bgb.1456.3.1.objection-or-revocation-against-third-only-under-1412"
abbrev enrichmentSource := "bgb.1457.1.restitution-from-the-enriched-community-pool"

structure JointEnterprise where
  management : JointManagement
  id : String
  venture : String
  operator : String
  other : String
  commenced : Event
  independentlyOperated : Evidence := .unknown
  deriving Repr

def JointEnterprise.bound (e : JointEnterprise) (source : String) : Guard :=
  let c := e.management.community
  .all [e.management.authority source,
    .check "Unternehmen, betreibender Ehegatte und anderer Ehegatte sind bestimmt"
      (!e.id.isEmpty && !e.venture.isEmpty && c.marriage.contains e.operator &&
        c.marriage.contains e.other && e.operator != e.other),
    e.commenced.byCutoff source "Der selbständige Betrieb ist zur Zeit des geprüften Vorgangs aufgenommen" c.reviewedAt,
    fact source "Der bezeichnete Ehegatte betreibt genau dieses Erwerbsgeschäft selbständig" e.independentlyOperated]

structure SpousalConsent where
  spouse : String
  business : String
  declaration : String
  effective : Event
  allowsThisIndependentOperation : Evidence := .unknown
  deriving Repr

def SpousalConsent.covers (p : SpousalConsent) (e : JointEnterprise) : Guard :=
  let source := dispensationSource
  .all [.check "Die Einwilligung stammt vom anderen Ehegatten und betrifft den Betrieb dieses Erwerbsgeschäfts"
      (p.spouse == e.other && p.business == e.id && !p.declaration.isEmpty),
    p.effective.byCutoff source "Die Einwilligung ist bis zum geprüften Vorgang rechtlich wirksam geworden" e.management.community.reviewedAt,
    fact source "Der andere Ehegatte hat wirksam in genau diesen selbständigen Geschäftsbetrieb eingewilligt"
      p.allowsThisIndependentOperation]

structure SpousalKnowledge where
  spouse : String
  business : String
  acquired : Event
  knowsThisIndependentOperation : Evidence := .unknown
  deriving Repr

def SpousalKnowledge.knows (k : SpousalKnowledge) (e : JointEnterprise) : Guard :=
  let source := acquiescenceSource
  if k.spouse != e.other || k.business != e.id then
    gap source "Der Kenntnisbeleg betrifft den anderen Ehegatten und den bezeichneten Betrieb"
  else .all [
    k.acquired.byCutoff source "Die erste Kenntnis vom tatsächlich aufgenommenen Geschäftsbetrieb ist zeitlich festgestellt"
      e.management.community.reviewedAt,
    (match k.acquired.time,e.commenced.time with
    | some known,some started => .check "Die tatsächliche selbständige Tätigkeit ist bei der Kenntniserlangung bereits aufgenommen" (started ≤ known)
    | _,_ => gap source "Geschäftsaufnahme und Kenntniserlangung sind zeitlich eingeordnet"),
    fact source "Der andere Ehegatte kennt diese selbständige Geschäftstätigkeit" k.knowsThisIndependentOperation]

def JointEnterprise.internalRestriction (e : JointEnterprise) (r : RestrictiveAct) : Guard :=
  .all [.check "Einspruch oder Widerruf stammt vom anderen Ehegatten und betrifft genau dieses Erwerbsgeschäft"
      (r.business == e.id && r.issuedBy == e.other && !r.id.isEmpty),
    r.operative.byCutoff oppositionSource "Der zugeordnete Einspruch oder Widerruf ist zwischen den Ehegatten rechtzeitig wirksam"
      e.management.community.reviewedAt,
    fact oppositionSource "Die Erklärung beschränkt den selbständigen Betrieb in dem hier geprüften Umfang"
      r.limitsThePermissionForThisIndependentBusiness]

structure BusinessReview where
  enterprise : JointEnterprise
  caseReview : Tick
  permission : Option SpousalConsent := none
  permissionFileComplete : Evidence := .unknown
  awareness : Option SpousalKnowledge := none
  restrictions : List RestrictiveAct := []
  publicity : List ExternalOpposition := []
  restrictionFileComplete : Evidence := .unknown
  deriving Repr

private def missingRecord (source label : String) (complete : Evidence) : Guard :=
  match complete with
  | .yes => .bottom
  | .disputed => fact source label .disputed
  | _ => gap source label

def BusinessReview.relevant (r : BusinessReview) (b : BusinessAction) (source : String) : Guard :=
  let e := r.enterprise
  let c := e.management.community
  .all [e.bound source,
    .check "Geschäft oder Rechtsstreit und beteiligte Personen sind diesem Betrieb und dem Prüfzeitraum zugeordnet"
      (b.enterprise == e.id && b.operator == e.operator && !b.id.isEmpty && !b.third.isEmpty &&
        b.third != b.operator && c.reviewedAt ≤ r.caseReview && r.caseReview ≤ c.agreement.contract.asOf),
    fact source "Genau dieses Rechtsgeschäft oder diesen Rechtsstreit bringt die selbständige Geschäftstätigkeit mit sich"
      b.arisesOutOfThisBusinessOperation]

def BusinessReview.direct (r : BusinessReview) : Guard :=
  let missing := missingRecord dispensationSource
    "Einwilligung des anderen Ehegatten für genau diesen Betrieb ist nach der vollständigen Akte geprüft" r.permissionFileComplete
  match r.permission with
  | some p => .any [p.covers r.enterprise,missing]
  | none => missing

def BusinessReview.knows (r : BusinessReview) : Guard :=
  match r.awareness with
  | some record => record.knows r.enterprise
  | none => gap acquiescenceSource "Kenntnis des anderen Ehegatten von diesem selbständigen Betrieb ist festgestellt"

def BusinessReview.restriction (r : BusinessReview) (applies : RestrictiveAct → Guard)
    (kind : Option OppositionKind := none) : Guard :=
  .any ((r.restrictions.filter (fun o => kind.all (· == o.kind))).map applies ++
    [missingRecord oppositionSource "Vollständigkeit der zum Betrieb zugeordneten Einspruchs- und Widerrufsakte ist geprüft"
      r.restrictionFileComplete])

def BusinessReview.tacit (r : BusinessReview) : Guard :=
  .all [r.enterprise.bound acquiescenceSource,r.knows,
    .deny (r.restriction r.enterprise.internalRestriction (some .objection))]

def BusinessReview.reinstatedAfter (r : BusinessReview) (restriction : RestrictiveAct) : Guard :=
  let source := oppositionSource
  let missing := missingRecord source
    "Die Einwilligungsakte ist auf eine nach dem Einspruch oder Widerruf neu erteilte Einwilligung geprüft" r.permissionFileComplete
  match r.permission with
  | some p =>
    let ordering := match p.effective.time,restriction.operative.time with
      | some permitted,some restricted =>
        if permitted == restricted then
          gap source "Die Reihenfolge von Beschränkung und neuer Einwilligung ist eindeutig"
        else .check "Die nachweislich neue Einwilligung ist nach der Beschränkung wirksam geworden" (restricted < permitted)
      | _,_ => gap source "Erklärung der Beschränkung und mögliche neue Einwilligung sind zeitlich eingeordnet"
    .any [.all [p.covers r.enterprise,ordering],missing]
  | none => missing

def BusinessReview.activeRestriction (r : BusinessReview) (restriction : RestrictiveAct) : Guard :=
  .all [r.enterprise.internalRestriction restriction,.deny (r.reinstatedAfter restriction)]

def BusinessReview.publicEffect (r : BusinessReview) (b : BusinessAction) : Guard :=
  let e := r.enterprise
  let c := e.management.community
  let relevant := r.relevant b oppositionSource
  if c.marriage.contains b.third then .bottom
  else .all [relevant,r.restriction (fun restriction =>
    let internal := r.activeRestriction restriction
    .all [internal,
      match r.publicity.filter (fun review => review.matches restriction b) with
      | [review] =>
        -- A decision whose legal finality is still undetermined cannot supply
        -- a negative finding about an opposition for that future judgment.
        let targetAvailable := review.externalSubject.availableSince.byCutoff oppositionSource
          "Der Vorgang oder das rechtskräftige Urteil liegt in der ausgewählten Bewertung vor" r.caseReview
        if targetAvailable.established false then
          gap oppositionSource "Die Drittwirkung für das konkrete Geschäft oder rechtskräftige Urteil ist für diese Bewertung gesondert zu prüfen"
        else review.againstThirdFor restriction c.agreement c.reviewedAt r.caseReview b oppositionSource relevant internal
      | [] => gap oppositionSource "Drittwirkung des konkreten Einspruchs oder Widerrufs für diese Person und diesen Vorgang ist geprüft"
      | _ => fact oppositionSource "Mehrere Drittbelege betreffen dieselbe Beschränkung für diesen Vorgang" .disputed])]

def BusinessReview.dispenses (r : BusinessReview) (b : BusinessAction) : Guard :=
  let c := r.enterprise.management.community
  let opposition :=
    if c.marriage.contains b.third then r.restriction r.activeRestriction else r.publicEffect b
  .all [r.relevant b dispensationSource,.any [r.direct,r.knows],.deny opposition]

def BusinessReview.addressFits (r : BusinessReview) (b : BusinessAction) : Guard :=
  match b.matter with
  | .unilateral recipient => .all [r.dispenses b,
    if recipient.isEmpty then gap addressSource "Der tatsächliche Adressat des bezeichneten einseitigen Rechtsgeschäfts ist bekannt"
    else .check "Adressat ist der selbständig betreibende Ehegatte" (recipient == r.enterprise.operator)]
  | _ => .bottom

def BusinessReview.rules (r : BusinessReview) (b : BusinessAction) : List (Branch String) :=
  let subject := r.enterprise.venture ++ " / " ++ b.id ++ " / " ++ b.third
  let roleTime := some r.enterprise.management.community.reviewedAt
  let common := [
    emit "erwerbsgeschaeft-bei-gemeinsamer-verwaltung-ohne-erneute-zustimmung" subject
      "Die gesonderte Zustimmung des anderen Ehegatten für den konkreten betrieblichen Vorgang ist entbehrlich."
      [dispensationSource] (r.dispenses b) roleTime,
    emit "kenntnis-des-anderen-ohne-einspruch-steht-einwilligung-gleich" subject
      "Die Kenntnis des anderen Ehegatten ohne Einspruch steht bei diesem selbständigen Betrieb einer Einwilligung gleich."
      [acquiescenceSource] r.tacit roleTime,
    emit "einspruch-oder-widerruf-bei-gemeinsamer-verwaltung-drittwirksam" subject
      "Der Einspruch oder Widerruf ist der bezeichneten dritten Person bei diesem Vorgang nach § 1412 entgegenhaltbar."
      [oppositionSource] (r.publicEffect b) (some r.caseReview)]
  match b.matter with
  | .unilateral _ => common ++ [
    emit "betriebliches-einseitiges-geschaeft-ist-an-betreibenden-ehegatten-zu-richten" subject
      "Das einseitige Rechtsgeschäft aus diesem Betrieb ist an den betreibenden Ehegatten zu richten."
      [addressSource] (r.dispenses b) roleTime,
    emit "betriebliches-einseitiges-geschaeft-wurde-an-richtigen-ehegatten-gerichtet" subject
      "Der bezeichnete Betreiber ist der Adressat des konkreten einseitigen Geschäfts."
      [addressSource] (r.addressFits b) roleTime]
  | _ => common

inductive ConsentBasis where
  | disposition (act : CommunityJointApproval.Disposition)
  | otherTransaction (consentRequired : Evidence) (existingConsent : Evidence)
  | unknown | disputed
  deriving Repr

structure UnapprovedAct where
  management : JointManagement
  id : String
  actor : String
  other : String
  occurred : Event
  actuallyUndertaken : Evidence := .unknown
  consent : ConsentBasis
  deriving Repr

def UnapprovedAct.lacksInitialApproval (a : UnapprovedAct) : Guard :=
  let source := enrichmentSource
  let c := a.management.community
  .all [a.management.authority source,
    .check "Rechtsgeschäft und die beiden Ehegatten sind bezeichnet"
      (!a.id.isEmpty && c.marriage.contains a.actor && c.marriage.contains a.other && a.actor != a.other),
    a.occurred.byCutoff source "Das Rechtsgeschäft wurde von dem bezeichneten Ehegatten vorgenommen" c.reviewedAt,
    (match a.occurred.time with
    | some actual => .check "Die gemeinschaftliche Verwaltung ist für den Zeitpunkt des Rechtsgeschäfts belegt" (actual == c.reviewedAt)
    | none => gap source "Zeitpunkt des konkret bezeichneten Rechtsgeschäfts ist bestimmt"),
    fact source "Gerade dieser Ehegatte hat das bezeichnete Rechtsgeschäft tatsächlich vorgenommen" a.actuallyUndertaken,
    match a.consent with
    | .disposition act =>
      let d := act.management.community
      if act.transaction == a.id && act.actor == a.actor && act.other == a.other &&
          d.marriage == c.marriage && d.agreement.contract.id == c.agreement.contract.id &&
          d.agreement.begins.time == c.agreement.begins.time && d.reviewedAt == c.reviewedAt then
        .all [a.management.authorityAt a.occurred act.management source,act.needsApproval source]
      else gap source "Der Verfügungsbefund und die bereicherungsrechtliche Prüfung betreffen dasselbe Geschäft"
    | .otherTransaction required actual => .all [
      fact source "Die Zustimmung des anderen Ehegatten war für das bezeichnete Geschäft bei Vornahme erforderlich" required,
      .deny (fact source "Die erforderliche Zustimmung zu diesem Rechtsgeschäft lag bei Vornahme vor" actual)]
    | .unknown => gap source "Erforderlichkeit und Fehlen der Zustimmung sind für dieses Geschäft geprüft"
    | .disputed => fact source "Erforderlichkeit oder Fehlen der Zustimmung sind beim konkreten Geschäft streitig" .disputed]

inductive RatificationReview where
  | recorded (atTime : Tick) (noEffectiveRatification : Evidence)
  | unknown | disputed
  deriving Repr

def RatificationReview.withoutRatification (r : RatificationReview) (assessment : Tick) : Guard :=
  let source := enrichmentSource
  match r with
  | .recorded through absent =>
    if through == assessment then
      fact source "Die auf dieses Geschäft bezogene nachträgliche Genehmigung fehlt nach Prüfung zum Bewertungszeitpunkt" absent
    else gap source "Eine etwaige nachträgliche Genehmigung ist zum konkreten Bewertungszeitpunkt geprüft"
  | .unknown => gap source "Eine mögliche nachträgliche Genehmigung ist für dieselbe Bereicherung und den Bewertungszeitpunkt geprüft"
  | .disputed => fact source "Die Wirksamkeit der nachträglichen Genehmigung ist streitig" .disputed

structure RestitutionEvidence where
  transaction : String
  marriageContract : String
  item : String
  claimant : String
  assessedAt : Tick
  review : EnrichmentReview
  deriving Repr

structure PoolGain where
  transaction : UnapprovedAct
  claimant : String
  item : String
  received : Event
  assessment : Tick
  advantageCausedByThisAct : Evidence := .unknown
  advantageEnteredThisPool : Evidence := .unknown
  restitution : Option RestitutionEvidence := none
  ratification : RatificationReview := .unknown
  deriving Repr

def PoolGain.basis (r : PoolGain) : Guard :=
  let source := enrichmentSource
  let c := r.transaction.management.community
  .all [r.transaction.lacksInitialApproval,
    .check "Gegenstand, beanspruchende Person und Zeitpunkt der Prüfung sind bestimmt"
      (!r.item.isEmpty && !r.claimant.isEmpty && c.reviewedAt ≤ r.assessment &&
        r.assessment ≤ c.agreement.contract.asOf),
    r.received.byCutoff source "Der bezeichnete Vermögensvorteil ist bis zur Bewertung erlangt" r.assessment,
    (match r.received.time,r.transaction.occurred.time with
    | some received,some act => .check "Der durch das Geschäft verursachte Vorteil tritt beim oder nach dem Geschäft ein" (act ≤ received)
    | _,_ => gap source "Vornahme und dadurch bewirkter Vermögensvorteil sind zeitlich zugeordnet"),
    fact source "Das bezeichnete Rechtsgeschäft hat gerade den Vermögensvorteil bewirkt" r.advantageCausedByThisAct,
    fact source "Der Vermögensvorteil gelangte in das bezeichnete Gesamtgut" r.advantageEnteredThisPool]

def PoolGain.restoration (r : PoolGain) : Guard :=
  let source := enrichmentSource
  .all [r.basis,r.ratification.withoutRatification r.assessment,
    match r.restitution with
    | some proof =>
      if proof.transaction == r.transaction.id &&
          proof.marriageContract == r.transaction.management.community.agreement.contract.id &&
          proof.item == r.item && proof.claimant == r.claimant && proof.assessedAt == r.assessment then
        proof.review.assessed r.item source
      else gap source "Bereicherungsrechtliche Beurteilung ist Gegenstand, Person, Gesamtgut und Prüfzeitpunkt genau zugeordnet"
    | none => gap source "Anspruch und Umfang der Herausgabe nach §§ 812 ff. sind für diesen Vorteil geprüft"]

def PoolGain.rules (r : PoolGain) : List (Branch String) :=
  let subject := r.transaction.id ++ " / " ++ r.item ++ " / " ++ r.claimant
  let review := r.restitution.map (·.review) |>.getD .unknown
  [emit "fehlende-zustimmung-und-bereicherung-des-gemeinschaftlich-verwalteten-gesamtguts" subject
    "Das zustimmungsbedürftige Rechtsgeschäft eines Ehegatten hat ohne die notwendige Zustimmung das bezeichnete Gesamtgut bereichert."
    [enrichmentSource] r.basis r.received.time,
   emit "herausgabe-aus-dem-durch-einzelgeschaeft-bereicherten-gesamtgut" subject
    review.outcome [enrichmentSource] r.restoration (some r.assessment)]

end GermanLegalLean.BGB.CommunityJointBusiness
