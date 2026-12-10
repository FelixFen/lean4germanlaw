import GermanLegalLean.Statutes.BGB.CommunitySoleManagement

namespace GermanLegalLean.BGB.CommunityJointManagement

open FamilySupport CommunityAssetHoldings CommunityAssetAdministration CommunitySoleManagement
open KinshipAndParentage (Event)

abbrev jointDispositionSource := "bgb.1450.1.1.joint-power-to-dispose-of-the-pool"
abbrev jointLitigationSource := "bgb.1450.1.1.joint-power-to-conduct-pool-litigation"
abbrev jointPossessionSource := "bgb.1450.1.2.joint-possession-of-pool-things"
abbrev receiptSource := "bgb.1450.2.1.one-spouse-suffices-as-addressee-for-joint-declaration"
abbrev cooperationSource := "bgb.1451.1.reciprocal-cooperation-duty-for-proper-pool-management"
abbrev substitutionTransactionSource := "bgb.1452.1.1.court-replaces-unjustifiably-refused-approval-of-necessary-transaction"
abbrev substitutionLitigationSource := "bgb.1452.1.1.court-replaces-unjustifiably-refused-approval-of-necessary-litigation"
abbrev personalSubstitutionSource := "bgb.1452.2.1.corresponding-replacement-for-personal-affairs-affecting-pool"

structure JointManagement where
  community : Community
  arrangement : ManagementChoice
  deriving Repr

def JointManagement.authority (g : JointManagement) (source : String) : Guard :=
  .all [g.community.active source,
    match g.arrangement.mode g.community with
    | some .joint => .any [g.arrangement.explicit g.community,g.arrangement.fallback]
    | some (.sole _) => .bottom
    | none => .any [g.arrangement.explicit g.community,g.arrangement.fallback]]

def JointManagement.authorityAt (period : JointManagement) (e : Event) (past : JointManagement) (source : String) : Guard :=
  let now := period.community
  let old := past.community
  if old.marriage != now.marriage || old.agreement.contract.id != now.agreement.contract.id ||
      old.agreement.begins.time != now.agreement.begins.time || e.time != some old.reviewedAt then
    gap source "Die Verwaltungsform ist bei Vornahme des Vorgangs in derselben Gütergemeinschaft festgestellt"
  else
    let sameMomentConflict := match period.arrangement.mode now,past.arrangement.mode old with
      | some .joint,some (.sole _) | some (.sole _),some .joint => now.reviewedAt == old.reviewedAt
      | _,_ => false
    if sameMomentConflict then
      fact source "Für dieselbe Zeitmarke sind gemeinschaftliche und alleinige Verwaltung belegt" .disputed
    else past.authority source

inductive JointMatter where
  | disposition (subject : Classification)
  | litigation (docket : String) (preciselyRelatesToThisPool : Evidence)
  | possession (subject : Classification) (isLegallyAThing : Evidence)
  deriving Repr

def JointMatter.source : JointMatter → String
  | .disposition _ => jointDispositionSource
  | .litigation .. => jointLitigationSource
  | .possession .. => jointPossessionSource

def JointMatter.aboutPool (q : JointMatter) (g : JointManagement) : Guard :=
  match q with
  | .disposition asset => Classification.inSamePool asset g.community
  | .possession asset thing => .all [Classification.inSamePool asset g.community,
    fact jointPossessionSource "Der zugeordnete Vermögensgegenstand ist eine Sache" thing]
  | .litigation docket contains => .all [
    .check "Der bezeichnete Rechtsstreit ist eindeutig bestimmt" !docket.isEmpty,
    fact jointLitigationSource "Der Rechtsstreit bezieht sich gerade auf dieses Gesamtgut" contains]

structure JointParticipation where
  matter : String
  marriageContract : String
  firstActor : String
  secondActor : String
  atTime : Tick
  jointActLegallyBindsBothSpouses : Evidence := .unknown
  deriving Repr

structure JointActionReview where
  management : JointManagement
  id : String
  subject : JointMatter
  participation : Option JointParticipation := none
  deriving Repr

def JointActionReview.jointPower (r : JointActionReview) : Guard := .all [
  r.management.authority r.subject.source,
  .check "Der beurteilte Verwaltungsvorgang ist bezeichnet" !r.id.isEmpty,
  r.subject.aboutPool r.management]

def JointActionReview.actedTogether (r : JointActionReview) : Guard :=
  let source := r.subject.source
  let g := r.management.community
  .all [r.jointPower,
    match r.participation with
    | some p =>
      if p.matter == r.id && p.marriageContract == g.agreement.contract.id && p.atTime == g.reviewedAt then
        .all [.check "Mitwirkung ist den beiden verschiedenen Ehegatten für denselben Vorgang zugeordnet"
            (g.marriage.contains p.firstActor && g.marriage.contains p.secondActor && p.firstActor != p.secondActor),
          fact source "Die Ehegatten haben nach Prüfung der Erklärungen, Rollen und gegebenenfalls Vertretung gemeinschaftlich gehandelt"
            p.jointActLegallyBindsBothSpouses]
      else gap source "Der Beteiligungsbeleg betrifft genau diesen Verwaltungsvorgang und dessen Zeitpunkt"
    | none => gap source "Tatsächliche Mitwirkung beider Ehegatten bei diesem Vorgang ist festgestellt"]

def JointActionReview.rules (r : JointActionReview) : List (Branch String) :=
  let subject := r.management.community.agreement.contract.id ++ " / " ++ r.id
  let source := r.subject.source
  let event := some r.management.community.reviewedAt
  let (label,message) := match r.subject with
    | .disposition _ => ("verfuegung-ueber-gesamtgut-grundsaetzlich-gemeinsam",
      "Die Ehegatten sind nach dem geprüften Grundtatbestand nur gemeinschaftlich zur Verfügung über diesen Gesamtgutsgegenstand berechtigt.")
    | .litigation .. => ("gesamtgutsrechtsstreit-grundsaetzlich-gemeinsam",
      "Die Ehegatten sind nach dem geprüften Grundtatbestand nur gemeinschaftlich zur Führung dieses Rechtsstreits berechtigt.")
    | .possession .. => ("besitz-an-gesamtgutssache-gebuehrt-beiden",
      "Der Besitz an der konkret zugeordneten Sache des Gesamtguts gebührt beiden Ehegatten gemeinschaftlich.")
  [emit label subject message [source] r.jointPower event,
   emit "beide-ehegatten-haben-am-gesamtgutsvorgang-mitgewirkt" subject
    "Die gemeinschaftliche Beteiligung beider Ehegatten am bezeichneten Verwaltungsvorgang ist belegt."
    [source] r.actedTogether event]

structure JointDeclaration where
  management : JointManagement
  statement : String
  addressee : String
  emitted : Event
  mustBeAddressedToTheTwoSpouses : Evidence := .unknown
  managementAtEmission : Option JointManagement := none
  deriving Repr

def JointDeclaration.receiverFits (d : JointDeclaration) : Guard := .all [
  .check "Die Erklärung ist bezeichnet. Der Empfänger ist einer der beiden Ehegatten"
    (!d.statement.isEmpty && d.management.community.marriage.contains d.addressee),
  fact receiptSource "Die Erklärung ist nach der maßgeblichen rechtlichen Beurteilung gegenüber beiden Ehegatten abzugeben"
    d.mustBeAddressedToTheTwoSpouses]

def JointDeclaration.sufficientRecipient (d : JointDeclaration) : Guard :=
  .all [d.management.authority receiptSource,d.receiverFits]

def JointDeclaration.sourceAtEmission (d : JointDeclaration) : Guard :=
  match d.managementAtEmission with
  | some past => d.management.authorityAt d.emitted past receiptSource
  | none =>
    if d.emitted.time == some d.management.community.reviewedAt then d.management.authority receiptSource
    else gap receiptSource "Die gemeinschaftliche Verwaltungsform bei der tatsächlichen Abgabe ist festgestellt"

def JointDeclaration.fulfillsAddresseeRequirement (d : JointDeclaration) : Guard := .all [
  d.receiverFits,d.sourceAtEmission,
  d.emitted.byCutoff receiptSource "Die Erklärung ist dem konkret bezeichneten Ehegatten gegenüber abgegeben"
    d.management.community.reviewedAt]

def JointDeclaration.rules (d : JointDeclaration) : List (Branch String) :=
  let subject := d.statement ++ " / " ++ d.addressee
  [emit "einer-der-ehegatten-ist-ausreichender-adressat" subject
    "Bei gemeinschaftlicher Verwaltung genügt für diese Erklärung die Abgabe gegenüber dem bezeichneten Ehegatten."
    [receiptSource] d.sufficientRecipient (some d.management.community.reviewedAt),
   emit "abgabe-gegenueber-einem-ehegatten-erfuellt-adressatenanforderung" subject
    "Die nachgewiesene Abgabe gegenüber einem Ehegatten erfüllt die hier geprüfte Adressatenanforderung."
    [receiptSource] d.fulfillsAddresseeRequirement d.emitted.time]

structure CooperationReview where
  management : JointManagement
  actor : String
  beneficiary : String
  measure : String
  neededForProperManagementOfThisPool : Evidence := .unknown
  deriving Repr

def CooperationReview.obliged (r : CooperationReview) : Guard :=
  let m := r.management.community.marriage
  .all [r.management.authority cooperationSource,
    .check "Maßnahme und Adressaten der gegenseitigen Pflicht sind bezeichnet"
      (!r.measure.isEmpty && m.contains r.actor && m.contains r.beneficiary && r.actor != r.beneficiary),
    fact cooperationSource "Die konkrete Maßnahme ist zur ordnungsmäßigen Verwaltung genau dieses Gesamtguts erforderlich"
      r.neededForProperManagementOfThisPool]

def CooperationReview.rule (r : CooperationReview) : Branch String :=
  emit "ehegatte-muss-an-erforderlicher-massnahme-mitwirken"
    (r.measure ++ " / " ++ r.actor ++ " / " ++ r.beneficiary)
    "Der bezeichnete Ehegatte ist dem anderen zur Mitwirkung an der für die ordnungsmäßige Gesamtgutsverwaltung notwendigen Maßnahme verpflichtet."
    [cooperationSource] r.obliged (some r.management.community.reviewedAt)

inductive SubstitutionCause where
  | poolTransaction (necessaryForProperAdministration : Evidence)
  | poolLitigation (necessaryForProperAdministration : Evidence)
  | personalTransaction (necessaryForPersonalAffairs : Evidence) (ineffectiveAgainstPoolWithoutConsent : Evidence)
  deriving Repr

def SubstitutionCause.source : SubstitutionCause → String
  | .poolTransaction _ => substitutionTransactionSource
  | .poolLitigation _ => substitutionLitigationSource
  | .personalTransaction .. => personalSubstitutionSource

def SubstitutionCause.qualifies (g : SubstitutionCause) : Guard :=
  let source := g.source
  match g with
  | .poolTransaction necessary =>
    fact source "Das bestimmte Rechtsgeschäft ist zur ordnungsmäßigen Verwaltung des Gesamtguts erforderlich" necessary
  | .poolLitigation necessary =>
    fact source "Die Führung des bezeichneten Rechtsstreits ist zur ordnungsmäßigen Verwaltung des Gesamtguts erforderlich" necessary
  | .personalTransaction necessary poolEffect => .all [
    fact source "Das bezeichnete Rechtsgeschäft ist zur ordnungsmäßigen Besorgung der eigenen Angelegenheiten erforderlich" necessary,
    fact source "Das Geschäft kann ohne die Zustimmung des anderen Ehegatten für das Gesamtgut nicht wirksam vorgenommen werden" poolEffect]

inductive FilingContext where
  | whileJointlyManaged (managementAtFiling : JointManagement)
  | earlier (remainsLegallyApplicableToThisPetition : Evidence)
  | unknown | disputed
  deriving Repr

structure JointCourtPetition where
  management : JointManagement
  cause : SubstitutionCause
  action : String
  asking : String
  other : String
  tribunal : String
  petition : String
  filed : Event
  legalFilingContext : FilingContext
  competentFamilyCourt : Evidence := .unknown
  identicalApprovalIsNecessaryAndWasRefused : Evidence := .unknown
  withoutSufficientReason : Evidence := .unknown
  exactPetitionLegallyAssigned : Evidence := .unknown
  deriving Repr

def JointCourtPetition.filingApplies (r : JointCourtPetition) : Guard :=
  let source := r.cause.source
  match r.legalFilingContext with
  | .whileJointlyManaged period => r.management.authorityAt r.filed period source
  | .earlier continuing =>
    fact source "Die frühere Antragstellung wirkt für genau diese gerichtliche Zustimmungsersetzung rechtlich fort" continuing
  | .unknown => gap source "Verwaltungsform bei Antragstellung oder rechtliche Fortwirkung einer früheren Antragstellung ist geprüft"
  | .disputed => fact source "Verwaltungsform bei Antragstellung oder ihre rechtliche Fortwirkung ist streitig" .disputed

def JointCourtPetition.replacement (r : JointCourtPetition) : Guard :=
  let source := r.cause.source
  let c := r.management.community
  .all [
    r.management.authority source,r.cause.qualifies,
    .check "Beteiligte, Gericht, Antrag und die zugeordnete Maßnahme sind bestimmt"
      (c.marriage.contains r.asking && c.marriage.contains r.other && r.asking != r.other &&
        !r.action.isEmpty && !r.tribunal.isEmpty && !r.petition.isEmpty),
    r.filed.byCutoff source "Der bezeichnete Antrag ist zum Prüfzeitpunkt gestellt" c.reviewedAt,
    r.filingApplies,
    fact source "Für diesen Antrag ist das bezeichnete Gericht als Familiengericht zuständig" r.competentFamilyCourt,
    fact source "Der beim Familiengericht gestellte Antrag betrifft gerade diese notwendige Zustimmung" r.exactPetitionLegallyAssigned,
    fact source "Der andere Ehegatte hat die konkret erforderliche Zustimmung verweigert"
      r.identicalApprovalIsNecessaryAndWasRefused,
    fact source "Die Verweigerung erfolgte ohne ausreichenden Grund" r.withoutSufficientReason]

def JointCourtPetition.rule (r : JointCourtPetition) : Branch String :=
  emit "familiengericht-kann-bei-gemeinschaftlicher-verwaltung-zustimmung-ersetzen"
    (r.petition ++ " / " ++ r.action ++ " / " ++ r.asking)
    "Das Familiengericht kann die für den bezeichneten Vorgang notwendige Zustimmung des anderen Ehegatten auf Antrag ersetzen."
    [r.cause.source] r.replacement r.filed.time

end GermanLegalLean.BGB.CommunityJointManagement
