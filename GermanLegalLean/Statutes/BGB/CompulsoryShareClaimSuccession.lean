import GermanLegalLean.Statutes.BGB.CompulsoryShareEqualization
import GermanLegalLean.Statutes.BGB.CompulsoryShareElections
import GermanLegalLean.Statutes.BGB.ClaimReleaseAndAssignment
import GermanLegalLean.Statutes.BGB.InheritanceAvoidance

namespace GermanLegalLean.BGB.CompulsoryShareClaimSuccession

open CompulsoryShareBasics (EligibleClaimant LiableHeir ExclusionByDisposition ClaimKey QuotaBasis fact gap emit)
open CompulsoryShareElections (HeirElection Legatee ElectionFile)
open ClaimReleaseAndAssignment (Assignment ClaimRef Share)
open PerformanceBreach (Occurrence)

abbrev emergenceSource := "bgb.2317.1.1.compulsory-share-claim-arises-at-the-inheritance-opening"
abbrev inheritanceSource := "bgb.2317.2.1.compulsory-share-claim-is-inheritable"
abbrev assignmentSource := "bgb.2317.2.1.compulsory-share-claim-is-assignable"

inductive Entitlement where
  | excluded (disposition : ExclusionByDisposition)
  | ordinarySupplement (retained : CompulsoryShareBasics.RetainedInheritanceShare) (quota : QuotaBasis)
  | afterHeirDisclaimer (election : HeirElection)
  | afterLegacyDisclaimer (legatee : Legatee) (file : ElectionFile) (quota : QuotaBasis)
  | equalizedSupplement (calculation : CompulsoryShareEqualization.Review) (retained : CompulsoryShareEqualization.RetainedHeirship)
  | reviewed (claim : ClaimKey) (debtor andProvision : String) (claimExistsInTheSpecifiedScope : Evidence)
  | unknown | disputed

def Entitlement.origin : Entitlement → Option String
  | .excluded will => some ("§ 2303 · " ++ will.instrument ++ " · " ++ will.clause)
  | .ordinarySupplement left _ => some ("§ 2305 · " ++ left.instrument ++ " · " ++ left.clause)
  | .afterHeirDisclaimer e => some ("§ 2306 · " ++ e.appointment.instrument ++ " · " ++ e.appointment.heirClause)
  | .afterLegacyDisclaimer l .. => some ("§ 2307 · " ++ l.grant.legacy.scope.subject)
  | .equalizedSupplement _ left => some ("§ 2316 Abs. 2 · " ++ left.actualInheritance)
  | .reviewed _ _ provision _ => some provision
  | .unknown | .disputed => none

def Entitlement.establishedFor (p : Entitlement) (a : EligibleClaimant) (h : LiableHeir) : Guard :=
  match p with
  | .excluded will => a.claimAgainst will h
  | .ordinarySupplement left q => left.claimAgainst a h q
  | .afterHeirDisclaimer e => .all [
      .check "Die bestimmte aus der Erbausschlagung folgende Pflichtteilsposition betrifft genau diese Person" (e.claimant.key == a.key),
      e.claim h]
  | .afterLegacyDisclaimer l f q => .all [
      .check "Anspruchsteller und ausschlagender Vermächtnisnehmer beziehen sich auf dieselbe Pflichtteilsposition" (l.claimant.key == a.key),
      l.compulsoryClaimBeforeLegacy h q,f.disclaimed l]
  | .equalizedSupplement c left => .all [
      .check "Die konkrete ausgleichungsbezogene Rechnungsposition ist demselben Pflichtteilsberechtigten zugeordnet" (c.claimant.key == a.key),
      left.moreOwed c h]
  | .reviewed claim debtor provision e => .all [a.eligible,h.isOtherHeir a emergenceSource,
      .check "Die gesondert geprüfte Anspruchsgrundlage betrifft diesen konkreten Gläubiger und Schuldner"
        (claim == a.key && debtor == h.person && !provision.isEmpty),
      fact emergenceSource "Der bezeichnete Pflichtteilsanspruch besteht dem Grunde nach aus der genannten Vorschrift" e]
  | .unknown => gap emergenceSource "Die zugrundeliegende Pflichtteilsberechtigung hängt von einer noch konkret zu prüfenden Anspruchsgrundlage ab"
  | .disputed => fact emergenceSource "Die zugrundeliegende Pflichtteilsberechtigung ist streitig" .disputed

structure Claim where
  claimant : EligibleClaimant
  debtor : LiableHeir
  identity : ClaimRef
  opening : Occurrence
  basis : Entitlement

def Claim.subject (c : Claim) : String := c.identity.id ++ " · " ++ c.claimant.subject ++ " · " ++ c.debtor.person

def Claim.arises (c : Claim) : Guard := .all [
  c.claimant.estate.death,
  .check "Anspruch, Rechtsgrund, ursprünglicher Pflichtteilsberechtigter, Erbe und konkreter Erbfall stimmen überein"
    (c.identity.originalCreditor == c.claimant.beneficiary.id && c.identity.debtor == c.debtor.person &&
      !c.identity.id.isEmpty && !c.identity.legalOrigin.isEmpty && !c.opening.name.isEmpty &&
      c.opening.atTime == c.claimant.estate.fallAt),
  c.opening.observed c.claimant.estate.asOf "Der genau bezeichnete Erbfall löst den Anspruch aus" [emergenceSource],
  match c.basis.origin with
  | some origin => .check "Die Anspruchskennung nennt gerade den ermittelten Anspruchsgrund" (c.identity.legalOrigin == origin)
  | none => .top,
  c.basis.establishedFor c.claimant c.debtor]

def Claim.inheritable (c : Claim) : Guard := c.arises
def Claim.assignable (c : Claim) : Guard := c.arises

structure AssignmentReview where
  claim : ClaimKey
  assignment : Assignment

def AssignmentReview.checkedDisposition (r : AssignmentReview) : Guard :=
  let a := r.assignment
  match a.attachment with
  | some p =>
    if p.basis == .conditionalProtection && p.mayBeAttachedInThisExtent == .no then
      .all [{a with attachment := some {p with mayBeAttachedInThisExtent := .unknown}}.effective,
        gap assignmentSource "Die konkrete Auswirkung des besonderen Pfändungsschutzes auf die rechtsgeschäftliche Abtretung dieses Pflichtteilsanspruchs ist rechtlich geprüft"]
    else a.effective
  | none => a.effective

def AssignmentReview.conveys (r : AssignmentReview) (c : Claim) : Guard :=
  let a := r.assignment
  .all [c.assignable,
    .check "Die konkret geprüfte Abtretung betrifft genau den identifizierten Pflichtteilsanspruch und seinen ursprünglichen Rechtsgrund"
      (r.claim == c.claimant.key && a.claim.claim == c.identity && a.claim.asOf == c.claimant.estate.asOf),
    (match a.life with
     | .existing birth proved => .all [
         if birth.name == c.opening.name && birth.atTime != c.opening.atTime && birth.established == .yes &&
             c.opening.established == .yes then
           fact assignmentSource "Dasselbe Entstehungsereignis dieser Forderung trägt zwei ausdrücklich bestätigte Zeitpunkte" .disputed
         else .check "Die Abtretungsakte weist diesen konkret beim Erbfall entstandenen Zahlungsanspruch aus"
             (birth.name == c.opening.name && birth.atTime == c.opening.atTime),
         fact assignmentSource "Der maßgebliche übertragene Umfang ist in der Abtretungsakte rechtlich festgestellt" proved]
     | .future .. => gap assignmentSource "Eine zuvor vertraglich festgelegte Übertragung der künftigen Forderung ist im konkreten Fall gesondert zu prüfen"
     | .notExisting .yes => fact assignmentSource "Die behauptete Abtretung einer bestehenden Forderung widerspricht ihrer festgestellten Entstehung" .disputed
     | _ => gap assignmentSource "Die konkret übertragene Forderung ist diesem Entstehungsereignis zeitlich zugeordnet"),
    if a.agreement.concluded.name == c.opening.name && a.agreement.concluded.established == .yes && c.opening.established == .yes then
      fact assignmentSource "Entstehender Erbfall und rechtsgeschäftliche Abtretung tragen dieselbe Ereigniskennung" .disputed
    else if a.agreement.concluded.atTime == c.opening.atTime then
      gap assignmentSource "Die Reihenfolge von Erbfall und Abtretung der bereits bestehenden Forderung bei gleicher Zeitmarke ist festgestellt"
    else .top,
    r.checkedDisposition]

inductive NewHeirship where
  | expresslyAccepted (link : InheritanceAvoidance.Link) (act : String)
  | deemedAccepted (link : InheritanceAvoidance.Link)
  | directlyDevolved (successor : String) (actuallyAcquiredThisShareAtSecondDeath : Evidence)
  | unknown | disputed

structure InheritedClaim where
  originalClaim : ClaimKey
  right : ClaimRef
  laterEstate : InheritanceAcceptance.Context
  laterDeath : Occurrence
  taker : String
  inheritance : NewHeirship
  specifiedInheritedExtent : Share
  rightBelongedToDeceasedAtLaterDeath : Evidence := .unknown
  inheritedScopeDetermined : Evidence := .unknown

def InheritedClaim.bound (t : InheritedClaim) (c : Claim) : Guard := .all [
  c.inheritable,t.laterEstate.death,
  .check "Zweiter Erbfall betrifft den bisherigen Inhaber und genau die nachgelassene Forderung"
    (t.originalClaim == c.claimant.key && t.right == c.identity && t.laterEstate.decedent == c.identity.originalCreditor &&
      t.laterEstate.estate != c.claimant.estate.estate && t.laterEstate.id != c.claimant.estate.id &&
      t.laterEstate.asOf == c.claimant.estate.asOf && t.laterEstate.fallAt == t.laterDeath.atTime &&
      t.laterEstate.heir == t.taker && !t.laterDeath.name.isEmpty),
  (match t.specifiedInheritedExtent with
   | .whole => .top
   | .part id => .check "Der konkret vererbte Forderungsteil ist eigenständig bezeichnet" !id.isEmpty),
  t.laterDeath.observed c.claimant.estate.asOf "Späterer Erbfall des ursprünglich Pflichtteilsberechtigten ist belegt" [inheritanceSource],
  if t.laterDeath.name == c.opening.name && t.laterDeath.established == .yes && c.opening.established == .yes then
    fact inheritanceSource "Zwei für den Anspruch gesondert festgestellte Todesfälle teilen widersprüchlich dieselbe Ereigniskennung" .disputed
  else if t.laterDeath.atTime == c.opening.atTime then
    gap inheritanceSource "Die Reihenfolge von Anspruchsentstehung und zweitem Todesfall bei gleicher Zeitmarke ist festgestellt"
  else .check "Der Pflichtteilsanspruch war bereits vor dem zweiten Erbfall entstanden" (c.opening.atTime < t.laterDeath.atTime),
  fact inheritanceSource "Im konkreten Umfang gehörte der Anspruch beim späteren Tod noch zum Vermögen des ursprünglich Berechtigten"
    t.rightBelongedToDeceasedAtLaterDeath,
  fact inheritanceSource "Der Erbteil und die konkret übernommene Anspruchsposition sind in diesem Umfang rechtlich zugeordnet"
    t.inheritedScopeDetermined]

private def InheritedClaim.sameLink (t : InheritedClaim) (l : InheritanceAvoidance.Link) : Guard :=
  .check "Die Annahmeakte betrifft den zweiten Nachlass, dortigen Erblasser und bezeichneten Erben"
    (l.context.id == t.laterEstate.id && l.context.estate == t.laterEstate.estate && l.context.decedent == t.laterEstate.decedent &&
      l.context.heir == t.taker && l.context.fallAt == t.laterDeath.atTime && l.context.asOf == t.laterEstate.asOf)

def InheritedClaim.conveys (t : InheritedClaim) (c : Claim) : Guard :=
  .all [t.bound c,
    match t.inheritance with
    | .expresslyAccepted l eventId => .all [t.sameLink l,l.decision eventId .accept]
    | .deemedAccepted l => .all [t.sameLink l,l.deemedAcceptance]
    | .directlyDevolved person proved => .all [
        .check "Tatsächlich eingetretener Erbgang betrifft genau den bezeichneten Erwerber" (person == t.taker),
        fact inheritanceSource "Der Nachlass oder der konkret bezeichnete Anteil ist nach der geprüften Erbfolge auf diese Person übergegangen" proved]
    | .unknown => gap inheritanceSource "Rechtlich erheblicher Erwerb im konkret geprüften zweiten Erbfall ist festgestellt"
    | .disputed => fact inheritanceSource "Übergang der konkret zum Nachlass behaupteten Anspruchsposition ist streitig" .disputed]

def Claim.findings (c : Claim) (later : Option InheritedClaim := none) (assignment : Option AssignmentReview := none) : List (Branch String) :=
  let subject := c.subject
  let t := some c.opening.atTime
  let inherited := later.elim (gap inheritanceSource "Der tatsächliche spätere Erbgang für diese Forderung ist festzustellen") (·.conveys c)
  let assigned := assignment.elim (gap assignmentSource "Eine für genau diese Forderung rechtswirksame tatsächliche Abtretung ist festgestellt") (·.conveys c)
  let reportsShareEvent := match later,assignment with
    | some heir,some transfer => inherited.established && assigned.established &&
        heir.laterDeath.name == transfer.assignment.agreement.concluded.name
    | _,_ => false
  let checked (source : String) (route : Guard) :=
    if reportsShareEvent then .all [route,
      fact source "Positiv verknüpfte Abtretung und späterer Todesfall tragen im selben Rechtsnachfolgebericht dieselbe Ereigniskennung" .disputed]
    else route
  [emit "2317-the-particular-compulsory-share-claim-originates-at-the-opening-of-inheritance" subject
    "Der konkret bezeichnete Pflichtteilsanspruch ist nach dem festgestellten Anspruchsgrund beim Erbfall entstanden."
    emergenceSource c.arises t,
   emit "2317-the-specific-compulsory-share-claim-is-legally-inheritable" subject
    "Der konkret entstandene Pflichtteilsanspruch ist vererblich."
    inheritanceSource c.inheritable t,
   emit "2317-actual-later-succession-vests-this-claim-in-the-identified-heir" subject
    (later.elim "Der konkret bezeichnete Pflichtteilsanspruch ist im geprüften Umfang im zweiten Erbfall auf den bezeichneten Erben übergegangen."
      (fun e => s!"Im zweiten Erbfall ist der geprüfte Forderungsumfang auf {e.taker} übergegangen ({e.specifiedInheritedExtent.label})."))
    inheritanceSource (checked inheritanceSource inherited) (later.map (·.laterDeath.atTime)),
   emit "2317-the-specific-compulsory-share-claim-is-legally-assignable" subject
    "Der konkret entstandene Pflichtteilsanspruch ist als solcher übertragbar."
    assignmentSource c.assignable t,
   emit "2317-actual-valid-assignment-vests-this-compulsory-share-claim-in-the-assignee" subject
    (assignment.elim "Die nach den Abtretungsvorschriften geprüfte Erklärung überträgt genau den bezeichneten Pflichtteilsanspruch."
      (fun a => s!"Der geprüfte Forderungsumfang ist durch Abtretung auf {a.assignment.agreement.right} übergegangen ({a.assignment.claim.portion.share.label})."))
    assignmentSource (checked assignmentSource assigned) (assignment.bind (fun a => a.assignment.life.transferTick a.assignment.agreement))]

namespace Examples

open CompulsoryShareBasics.Examples (anna heir probate)
open ClaimReleaseAndAssignment (PartRef)

private def will : ExclusionByDisposition := ⟨anna.key,"Testament T33","Erbenausschluss C4",.yes⟩
private def opening : Occurrence := ⟨"Tod des Erblassers in Akte D16",160,.yes⟩
private def claim : Claim := ⟨anna,heir,
  ⟨"Pflichtteilsforderung K19", "§ 2303 · Testament T33 · Erbenausschluss C4",heir.person,anna.beneficiary.id⟩,
  opening,.excluded will⟩
private def taker := "Charlotte Alt"
private def later : InheritedClaim :=
  ⟨anna.key,claim.identity,⟨"Zweiter Nachlass N20","Späterer Erbfall der Anspruchstellerin",anna.beneficiary.id,
    "Nachlass von Anna",taker,310,400,.yes,.yes⟩,⟨"Todesfeststellung Anna D32",310,.yes⟩,taker,
    .directlyDevolved taker .yes,.whole,.yes,.yes⟩
private def buyer := "Emil Kauf"
private def entireClaim : PartRef := ⟨claim.identity,.whole⟩
private def assignment : AssignmentReview := ⟨anna.key,{
  claim := ⟨entireClaim,400,.yes,.yes⟩
  agreement := ⟨"Abtretungsvertrag A83",anna.beneficiary.id,buyer,entireClaim,⟨"Abschluss Abtretung t270",270,.yes⟩,.yes,.yes⟩
  creditor := ⟨entireClaim,anna.beneficiary.id,270,.yes⟩
  life := .existing opening .yes
  dischargeHistory := .none .yes
  content := some ⟨entireClaim,buyer,anna.beneficiary.id,270,.no⟩
  exclusion := .ruledOut .yes
  attachment := some ⟨entireClaim,"Abtretungsvertrag A83",270,.conditionalProtection,.yes⟩
}⟩
private def beforeClaim : InheritedClaim := {
  later with
  laterDeath.atTime := 150
  laterEstate.fallAt := 150 }
private def nonAttachable : AssignmentReview := {
  assignment with
  assignment.attachment := assignment.assignment.attachment.map (fun p => {p with mayBeAttachedInThisExtent := .no}) }
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxHeartbeats 38000000
set_option maxRecDepth 12000

theorem this_specific_claim_originates_at_death_when_its_distinct_basis_is_fulfilled :
    claim.arises.established && claim.inheritable.established && claim.assignable.established &&
    ({claim with opening.atTime := 161}.arises).established false &&
    ({claim with identity.legalOrigin := "Andere erbrechtliche Grundlage"}.arises).established false &&
    ({claim with basis := .excluded {will with effectiveExclusionFromSuccessionForThisPerson := .no}}.arises).established false &&
    openGuard ({claim with basis := .unknown}.arises) := by decide

theorem another_death_of_the_original_holder_can_pass_only_the_matching_right :
    (later.conveys claim).established &&
    ({later with right.legalOrigin := "Anderer Anspruch"}.conveys claim).established false &&
    (beforeClaim.conveys claim).established false &&
    disputed ({later with laterDeath.name := opening.name}.conveys claim) &&
    openGuard ({later with rightBelongedToDeceasedAtLaterDeath := .unknown}.conveys claim) := by decide

theorem abstract_assignability_does_not_dispose_of_the_particular_claim_without_the_assigned_legal_guards :
    (assignment.conveys claim).established &&
    (assignment.conveys {claim with identity.id := "Andere Forderung K21"}).established false &&
    claim.assignable.established &&
    openGuard ({assignment with assignment.attachment := none}.conveys claim) &&
    openGuard (nonAttachable.conveys claim) &&
    ({assignment with assignment.agreement.contractualDispositionEstablished := .no}.conveys claim).established false := by decide

theorem separate_established_transitions_can_never_share_the_same_record_as_the_relevant_legal_act :
    disputed ({assignment with assignment.life := .existing {opening with atTime := 171} .yes}.conveys claim) &&
    let rows := claim.findings (some {later with laterDeath.name := assignment.assignment.agreement.concluded.name}) (some assignment)
    rows.countP (fun row => disputed row.guard) == 2 &&
    rows.any (fun row => row.id == "2317-the-particular-compulsory-share-claim-originates-at-the-opening-of-inheritance" && row.guard.established) := by decide

private def row (id description : String) (results : List (Branch String)) : PackageCase :=
  ⟨"CPSC-" ++ id,description,results,some 400,[],
    ["Die Entstehung wird für einen bestimmten Pflichtteilsanspruch geprüft. Dessen Übergang verlangt ein eigenständig belegtes Rechtsgeschäft oder einen späteren Erbgang."]⟩

def cases : List PackageCase := [
  row "CLAIM-ARISES-AT-FIRST-DEATH" "Der Vater ist bei t=160 verstorben. Anna ist seine pflichtteilsberechtigte durch Testament ausgeschlossene Tochter; Beate ist Erbin."
    claim.findings,
  row "BASIS-UNKNOWN" "Der erste Erbfall ist festgestellt. Die konkret erforderliche Anspruchsgrundlage bleibt in der Fallakte offen."
    ({claim with basis := .unknown}.findings),
  row "DIFFERENT-LEGAL-ORIGIN" "Die als Pflichtteilsforderung bezeichnete Akte nennt einen anderen Rechtsgrund als die festgestellte ausschließende Verfügung."
    ({claim with identity.legalOrigin := "Forderung aus anderer Verfügung"}.findings),
  row "RIGHT-IN-SECOND-ESTATE" "Anna stirbt später bei t=310. Ihre rechtlich festgestellte Erbin erwirbt die zu diesem Zeitpunkt noch nachweislich Anna gehörende Forderung."
    (claim.findings (some later)),
  row "CONTRADICTORY-DEATH-IDENTITY" "Die beiden eigenständigen Todesfälle sollen trotz verschiedener festgestellter Zeitpunkte dieselbe konkrete Ereigniskennung tragen."
    (claim.findings (some {later with laterDeath.name := opening.name})),
  row "PATRIMONY-AT-SECOND-DEATH-OPEN" "Der zweite Erbgang ist belegt. Ungeklärt ist, ob Anna beim zweiten Erbfall noch Inhaberin des konkreten Anspruchs war."
    (claim.findings (some {later with rightBelongedToDeceasedAtLaterDeath := .unknown})),
  row "ACTUAL-ASSIGNMENT" "Der beim ersten Erbfall entstandene Anspruch wird bei t=270 durch belegten Vertrag abgetreten. Befugnis, Inhalt, Ausschluss und Pfändbarkeit sind zugeordnet geprüft."
    (claim.findings none (some assignment)),
  row "ATTACHABILITY-OPEN" "Es ist noch nicht festgestellt, ob der konkret zur Abtretung bestimmte Forderungsumfang für diesen Vorgang pfändbar ist."
    (claim.findings none (some {assignment with assignment.attachment := none})),
  row "SPECIAL-ENFORCEMENT-PROTECTION" "Die Beurteilung nach § 852 ZPO verneint die gegenwärtig durchsetzbare Pfändbarkeit. Ihre Wirkung auf die konkrete Abtretung ist rechtlich noch zu beurteilen."
    (claim.findings none (some nonAttachable)),
  row "DEATH-AND-ASSIGNMENT-IDENTITY-CLASH" "Die jeweils konkret an dieselbe Forderung gebundenen Belege für Abtretung bei t=270 und späteren Tod bei t=310 tragen widersprüchlich dieselbe Kennung."
    (claim.findings (some {later with laterDeath.name := assignment.assignment.agreement.concluded.name}) (some assignment)),
  row "NO-ASSIGNMENT-CONTRACT" "Eine Einigung über den konkret behaupteten Forderungsübergang ist ausdrücklich ausgeschlossen."
    (claim.findings none (some {assignment with assignment.agreement.contractualDispositionEstablished := .no}))]

end Examples

def package : Package := ⟨"compulsory-share-claim-succession",
  "Entstehung, Vererblichkeit und Übertragbarkeit des Pflichtteilsanspruchs nach § 2317 BGB",Examples.cases⟩

end GermanLegalLean.BGB.CompulsoryShareClaimSuccession
