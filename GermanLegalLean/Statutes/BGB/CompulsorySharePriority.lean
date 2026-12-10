import GermanLegalLean.Statutes.BGB.CompulsoryShareElections
import GermanLegalLean.Statutes.BGB.InheritanceAvoidance

namespace GermanLegalLean.BGB.CompulsorySharePriority

open CompulsoryShareBasics (EligibleClaimant ExclusionByDisposition LiableHeir ClaimKey estateKey fact gap emit)
open CompulsoryShareElections (HeirElection Legatee ElectionFile)
open IntestateSuccession (Tree)

abbrev claimSource := "bgb.2309.1.nearer-descendants-compulsory-share-excludes-parent-or-remote-descendant-in-scope"
abbrev acceptanceSource := "bgb.2309.1.nearer-descendants-acceptance-of-left-benefit-excludes-parent-or-remote-descendant-in-scope"

private def examinedPath (path : List String) (choices : List Tree) : Guard :=
  match path with
  | [] => .bottom
  | name :: rest =>
    match choices.filter (·.id == name) with
    | [.line _ legal _ children] =>
      .all [fact claimSource s!"Die rechtlich zugeordnete Abstammungskante zu {name} ist belegt" legal,
        if rest.isEmpty then .top else examinedPath rest children]
    | [] => gap claimSource "Der konkrete Abstammungspfad ist im Familienbaum erfasst"
    | _ => fact claimSource "Derselbe gerichtete Abstammungspfad ist widersprüchlich mehrfach angegeben" .disputed
termination_by structural path

structure Proximity where
  remoter : EligibleClaimant
  nearer : EligibleClaimant
  family : IntestateSuccession.Facts
  nearerPath : List String
  remotePath : Option (List String) := none
  ruleOutsInHypotheticalStatutorySuccession : Evidence := .unknown
  deriving Repr

def Proximity.priorRelative (p : Proximity) : Guard :=
  let a := p.remoter
  let b := p.nearer
  let relevant := match a.relation with
    | .parent _ => .top
    | .descendant degree _ => match p.remotePath with
      | some path => .all [
          .check "Der näherstehende Abkömmling liegt vor dem entfernten Abkömmling in genau demselben Stamm"
            (path.getLast? == some a.beneficiary.id && p.nearerPath.isPrefixOf path &&
              p.nearerPath.length < path.length && path.length == degree && path.length == path.eraseDups.length),
          examinedPath path p.family.family.descendants.roots]
      | none => gap claimSource "Der rechtlich relevante Abstammungspfad des entfernteren Abkömmlings ist festgestellt"
    | .other | .survivingSpouse _ => .bottom
    | .unknown => gap claimSource "Elternstellung oder Stellung als entfernterer Abkömmling ist ermittelt"
    | .disputed => fact claimSource "Rechtliche Familienrolle des möglicherweise ausgeschlossenen Berechtigten ist streitig" .disputed
  .all [a.estate.death,a.role,b.role,p.family.family.reviewed,
    .check "Konkret näherer und fernerer Verwandter gehören zum selben Erbfall und sind verschiedene Personen"
      (estateKey a.estate == estateKey b.estate && estateKey a.estate == estateKey p.family.context &&
        a.beneficiary.id != b.beneficiary.id),
    (match b.relation with
     | .descendant degree _ => .check "Der nähere Abkömmling ist der Person am Ende des bezeichneten rechtlichen Familienpfads zugeordnet"
         (p.nearerPath.getLast? == some b.beneficiary.id && p.nearerPath.length == degree &&
           p.nearerPath.length == p.nearerPath.eraseDups.length)
     | .unknown => gap claimSource "Rechtliche Stellung als näherer Abkömmling ist bestimmt"
     | .disputed => fact claimSource "Rechtliche Stellung als näherer Abkömmling ist streitig" .disputed
     | _ => .bottom),
    examinedPath p.nearerPath p.family.family.descendants.roots,relevant,
    b.beneficiary.capable b.estate,
    fact claimSource "Unter Berücksichtigung der konkret relevanten weiteren gesetzlichen Voraussetzungen würde der bezeichnete Abkömmling diese Person in der gesetzlichen Erbfolge ausschließen"
      p.ruleOutsInHypotheticalStatutorySuccession]

structure Extent where
  excludedClaim : ClaimKey
  otherClaim : ClaimKey
  nearBenefit : String
  remoteScope : String
  legallyCorrespondsUnder2309 : Evidence := .unknown
  wholeRemoteClaim : Evidence := .unknown
  deriving Repr

def Extent.bound (x : Extent) (p : Proximity) (actualBenefit : String) (source : String) : Guard :=
  if actualBenefit.isEmpty then gap source "Die vorrangige konkrete Rechtsposition für den geprüften Umfang ist bezeichnet"
  else .all [
    .check "Prüfumfang und gleichzeitige anderweitige Rechtsposition betreffen dieselben Personen"
      (x.excludedClaim == p.remoter.key && x.otherClaim == p.nearer.key && !x.remoteScope.isEmpty && x.nearBenefit == actualBenefit),
    fact source "Der bezeichnete Ausschnitt ist die nach § 2309 von genau dieser vorrangigen Rechtsposition betroffene Reichweite"
      x.legallyCorrespondsUnder2309]

inductive RightToCompulsoryShare where
  | ordinary (excluded : ExclusionByDisposition) (heir : LiableHeir)
  | afterDisclaimer (election : HeirElection) (heir : LiableHeir)
  | afterDecliningLegacy (legacy : Legatee) (file : ElectionFile) (heir : LiableHeir) (q : CompulsoryShareBasics.QuotaBasis)
  | other (claim : ClaimKey) (benefit : String) (proved : Evidence)
  | unknown | disputed

def RightToCompulsoryShare.benefit : RightToCompulsoryShare → String
  | .ordinary d _ => d.clause
  | .afterDisclaimer e _ => e.appointment.heirClause
  | .afterDecliningLegacy l .. => l.grant.key.scope.clause
  | .other _ name _ => name
  | _ => ""

def RightToCompulsoryShare.satisfied (r : RightToCompulsoryShare) (a : EligibleClaimant) : Guard :=
  match r with
  | .ordinary d h => a.claimAgainst d h
  | .afterDisclaimer e h => .all [
      .check "Der nach Ausschlagung hergeleitete Pflichtteil betrifft den konkret näheren Abkömmling" (e.claimant.key == a.key),
      e.claim h]
  | .afterDecliningLegacy l f h q => .all [
      .check "Pflichtteil und ausgeschlagenes Vermächtnis gehören diesem näheren Abkömmling" (l.claimant.key == a.key),
      l.compulsoryClaimBeforeLegacy h q,f.disclaimed l]
  | .other claim name proved => .all [.check "Extern geprüfter Pflichtteilsanspruch ist der konkreten Person und Rechtsposition zugeordnet"
      (claim == a.key && !name.isEmpty),
      if proved == .yes && a.eligible.established false then
        fact claimSource "Der externe Zuspruch widerspricht einem feststehenden persönlichen Ausschlussgrund desselben näheren Abkömmlings" .disputed
      else fact claimSource "Der näherstehende Abkömmling hat in diesem Umfang einen Pflichtteilsanspruch" proved]
  | .unknown => gap claimSource "Pflichtteil des vorrangigen Abkömmlings ist rechtlich ermittelt"
  | .disputed => fact claimSource "Der Pflichtteilsanspruch des vorrangigen Abkömmlings ist streitig" .disputed

inductive AcceptedBenefit where
  | inheritance (link : InheritanceAvoidance.Link) (declaration : String)
  | deemedInheritance (link : InheritanceAvoidance.Link)
  | legacy (m : Legatee) (f : TestamentaryLegacyElection.Facts)
  | unknown | disputed

def AcceptedBenefit.benefit : AcceptedBenefit → String
  | .inheritance link _ | .deemedInheritance link => link.basisId
  | .legacy m _ => m.grant.key.scope.clause
  | _ => ""

private def AcceptedBenefit.inheritedContext (l : InheritanceAvoidance.Link) (a : EligibleClaimant) : Guard :=
  let c := l.context
  let p := a.estate
  .all [l.guard,
    .check "Die Annahme des Hinterlassenen betrifft denselben Erbfall und gerade den näheren Abkömmling"
      (c.id == p.id && c.estate == p.estate && c.decedent == p.decedent && c.fallAt == p.fallAt &&
        c.asOf == p.asOf && c.heir == a.beneficiary.id)]

def AcceptedBenefit.accepted (b : AcceptedBenefit) (a : EligibleClaimant) : Guard :=
  match b with
  | .inheritance link eventId => .all [inheritedContext link a,link.decision eventId .accept]
  | .deemedInheritance link => .all [inheritedContext link a,link.deemedAcceptance]
  | .legacy m f => .all [
      .check "Die wirksame Annahme ist der konkreten Zuwendung und dem näheren Abkömmling zugeordnet"
        (m.claimant.key == a.key && m.grant.original == a.beneficiary.id && f.grant.key == m.grant.key &&
          f.grant.legacy.scope.asOf == a.estate.asOf && f.grant.key.scope.caseId == a.estate.id &&
          f.grant.key.scope.estate == a.estate.estate && f.grant.key.scope.testator == a.estate.decedent &&
          f.grant.key.scope.fall == a.estate.fallAt),
      f.accepted]
  | .unknown => gap acceptanceSource "Annahme der dem näheren Abkömmling hinterlassenen Zuwendung ist geprüft"
  | .disputed => fact acceptanceSource "Die wirksame Annahme des Hinterlassenen durch den bezeichneten Abkömmling ist streitig" .disputed

structure Review where
  relationship : Proximity
  scope : Extent
  right : RightToCompulsoryShare := .unknown
  acceptance : AcceptedBenefit := .unknown

def Review.byRight (r : Review) : Guard :=
  .all [r.relationship.priorRelative,r.right.satisfied r.relationship.nearer,r.scope.bound r.relationship r.right.benefit claimSource]

def Review.byAcceptance (r : Review) : Guard :=
  .all [r.relationship.priorRelative,r.acceptance.accepted r.relationship.nearer,
    r.scope.bound r.relationship r.acceptance.benefit acceptanceSource]

def Review.excluded (r : Review) : Guard := .any [r.byRight,r.byAcceptance]

structure CompleteReview where
  claimant : EligibleClaimant
  candidates : List Review
  allLegallyPossibleNearerClaimsAndAcceptancesInScopeAreExamined : Evidence := .unknown

def CompleteReview.fullBar (a : CompleteReview) : Guard :=
  let concrete := a.candidates.filter (·.relationship.remoter.key == a.claimant.key)
  let whole := concrete.map (fun r => Guard.all [r.excluded,
    fact claimSource "Die gesondert geprüfte Reichweite erfasst den ganzen möglichen Pflichtteil dieser Person" r.scope.wholeRemoteClaim])
  if whole.any (·.established) then .any whole
  else if whole.any (fun g => g.gaps.any (·.evidence == .disputed)) then
    fact claimSource "Im konkret geprüften Pflichtteilsumfang sind die Vorrangbefunde streitig" .disputed
  else if a.allLegallyPossibleNearerClaimsAndAcceptancesInScopeAreExamined == .yes &&
      concrete.length == a.candidates.length && concrete.all (·.excluded.established false) then
    fact claimSource "Die vollständige Prüfung hat keinen nach § 2309 vorrangigen Pflichtteils- oder Annahmegrund ergeben" .no
  else gap claimSource "Der vollständige Ausschluss oder das sichere Fehlen jeder vorrangigen Position im ganzen Anspruchsumfang ist geprüft"

def CompleteReview.apply (a : CompleteReview) : EligibleClaimant :=
  let support := a.fullBar
  let result := if support.established then Evidence.yes else if support.established false then .no
    else if support.gaps.any (·.evidence == .disputed) then .disputed else .unknown
  {a.claimant with exclusionOfTheRemoterPersonUnder2309 := result}

def Review.findings (r : Review) : List (Branch String) :=
  let subject := r.relationship.remoter.subject ++ " · " ++ r.scope.remoteScope ++ " · " ++ r.relationship.nearer.beneficiary.id
  [emit "2309-nearers-existing-compulsory-share-excludes-the-remoter-person-to-the-examined-extent" subject
    "Der festgestellte Pflichtteilsanspruch des näheren Abkömmlings schließt den Pflichtteil der bezeichneten Person im genau geprüften Umfang aus."
    claimSource r.byRight,
   emit "2309-nearers-acceptance-of-the-left-benefit-excludes-the-remoter-person-to-the-examined-extent" subject
    "Die festgestellte Annahme durch den näheren Abkömmling schließt den Pflichtteil der bezeichneten Person im genau geprüften Umfang aus."
    acceptanceSource r.byAcceptance]

namespace Examples

open CompulsoryShareBasics.Examples (anna probate heir living)
open InheritanceAcceptance (ActionEvent Ground)

private def grandchild : EligibleClaimant := {
  anna with
  beneficiary := living "Enkelin Alba"
  relation := .descendant 2 .yes
  exclusionOfTheRemoterPersonUnder2309 := .unknown }
private def parent : EligibleClaimant := {
  anna with
  beneficiary := living "Vater Peter"
  relation := .parent .yes
  exclusionOfTheRemoterPersonUnder2309 := .unknown }
private def relativeFamily : IntestateSuccession.Family := {
  people := [anna.beneficiary,grandchild.beneficiary,parent.beneficiary,living "Anderer Stamm Paul"]
  legalRelationshipsReviewed := .yes
  descendants := ⟨[.line anna.beneficiary.id .yes .yes [.line grandchild.beneficiary.id .yes .yes []],
    .line "Anderer Stamm Paul" .yes .yes []],.yes⟩ }
private def family : IntestateSuccession.Facts := ⟨probate,relativeFamily,none,.yes,[],[]⟩
private def closeToGrandchild : Proximity := ⟨grandchild,anna,family,[anna.beneficiary.id],
  some [anna.beneficiary.id,grandchild.beneficiary.id],.yes⟩
private def closeToParent : Proximity := ⟨parent,anna,family,[anna.beneficiary.id],none,.yes⟩
private def concreteExclusion : ExclusionByDisposition := ⟨anna.key,"Testament T3","Erbausschluss A11",.yes⟩
private def ordinary : RightToCompulsoryShare := .ordinary concreteExclusion heir
private def full : Extent := ⟨grandchild.key,anna.key,ordinary.benefit,"Erfasster eigener Pflichtteilsumfang der Enkelin",.yes,.yes⟩
private def positive : Review := ⟨closeToGrandchild,full,ordinary,.unknown⟩
private def partialPriority : Review := {positive with scope.wholeRemoteClaim := .no}
private def blockedByClaim : CompleteReview := ⟨grandchild,[positive],.yes⟩
private def partlyBlocked : CompleteReview := ⟨grandchild,[partialPriority],.yes⟩
private def unknownControl : CompleteReview := ⟨grandchild,[{positive with right := .unknown}],.yes⟩
private def crossedStems : Review := {
  positive with relationship.remotePath := some ["Anderer Stamm Paul",grandchild.beneficiary.id] }

private def inheritanceContext : InheritanceAcceptance.Context := ⟨probate.id,"Belegte Annahme durch nähere Tochter",
  probate.decedent,probate.estate,anna.beneficiary.id,probate.fallAt,probate.asOf,.yes,.yes⟩
private def acceptedWhy : Ground := {id := "Erbeinsetzung K7",kind := .testament,directlyCalled := .yes}
private def accepted : ActionEvent := {
  id := "Annahme der Erbschaft E8"
  estate := probate.estate
  heir := anna.beneficiary.id
  kind := .accept
  declaredAt := 202
  time := 210
  scope := .specified [acceptedWhy.id]
  happened := .yes
  actor := .heir
  actorAuthorized := .yes
  conditioned := .no
  fixedToTime := .no
  mistakeAsToGround := .no }
private def legalAcceptance : InheritanceAvoidance.Link :=
  ⟨inheritanceContext,⟨inheritanceContext,[acceptedWhy],.yes,.no,[accepted],.yes⟩,acceptedWhy.id,.yes⟩
private def activeAcceptance : AcceptedBenefit := .inheritance legalAcceptance accepted.id
private def parentAffected : Extent :=
  ⟨parent.key,anna.key,acceptedWhy.id,"Geprüfter Pflichtteilsumfang des Elternteils",.yes,.yes⟩
private def acceptedWithParent : Review := ⟨closeToParent,parentAffected,.unknown,activeAcceptance⟩
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)
private def contradictoryExternal : Review := {
  positive with
  relationship.nearer.effectiveDeprivationOrUnworthiness := .yes
  right := .other anna.key ordinary.benefit .yes }

set_option maxRecDepth 20000
set_option maxHeartbeats 49000000

theorem a_nearer_compulsory_claim_excludes_only_the_established_scope_in_the_same_descendant_line :
    positive.byRight.established &&
    (crossedStems.byRight).established false &&
    blockedByClaim.fullBar.established && blockedByClaim.apply.eligible.established false &&
    partialPriority.byRight.established && openGuard partlyBlocked.fullBar &&
    disputed contradictoryExternal.byRight && openGuard contradictoryExternal.byRight &&
    openGuard unknownControl.fullBar &&
    openGuard (CompleteReview.fullBar ⟨grandchild,[],.unknown⟩) &&
    (CompleteReview.fullBar ⟨grandchild,[],.yes⟩).established false := by decide

theorem actually_accepting_the_inheritance_is_an_independent_qualified_reason_against_the_parent :
    acceptedWithParent.byAcceptance.established &&
    (CompleteReview.fullBar ⟨parent,[acceptedWithParent],.yes⟩).established &&
    ({acceptedWithParent with scope.nearBenefit := "Andere Erbenposition"}.byAcceptance).established false &&
    ({acceptedWithParent with
      acceptance := .inheritance {legalAcceptance with original.events := [{accepted with actorAuthorized := .no}]} accepted.id}.byAcceptance).established false &&
    openGuard ({acceptedWithParent with acceptance := .unknown}.byAcceptance) := by decide

private def row (id description : String) (results : List (Branch String)) : PackageCase :=
  ⟨"CPP-" ++ id,description,results,some probate.asOf,[],
    ["Der Rangvergleich ist an im Stamm benannte Personen, die konkrete Rechtsposition und den jeweils betroffenen Ausschnitt gebunden."]⟩

def cases : List PackageCase := [
  row "NEARER-DESCENDANT-CAN-CLAIM" "Die näherstehende Tochter aus demselben Stamm hat eigenen Pflichtteil. Die abschließende Prüfung erfasst den gesamten konkret geprüften Umfang der Enkelin."
    positive.findings,
  row "UNCONNECTED-DESCENDANT-LINE" "Der bekannte Pflichtteil einer anderen Linie ist dem Familienpfad der geprüften Enkelin nicht zugeordnet."
    crossedStems.findings,
  row "ONLY-PARTIAL-RESTRICTION" "Der nähere Abkömmling hat Pflichtteil. Fachlich geklärt ist hier nur der bezeichnete Teilumfang der Sperre, nicht der ganze Anspruch der Enkelin."
    partialPriority.findings,
  row "ACTUAL-ACCEPTANCE-EXCLUDES-PARENT" "Der Elternteil des Erblassers tritt hinter der Tochter zurück. Diese nimmt die konkret bezeichnete hinterlassene Erbschaft tatsächlich wirksam an."
    acceptedWithParent.findings,
  row "ACCEPTANCE-OF-DIFFERENT-BENEFIT" "Die korrekte Annahmeakte erfasst eine andere erbrechtliche Position als den behaupteten Umfang der Sperre."
    ({acceptedWithParent with scope.nearBenefit := "Andere Erbenposition"}.findings),
  row "UNRESOLVED-ACCEPTANCE" "Die Familienordnung und der mögliche Umfang stehen fest. Die tatsächliche Annahme der hinterlassenen Zuwendung ist offen."
    ({acceptedWithParent with acceptance := .unknown}.findings)]

end Examples

def package : Package := ⟨"compulsory-share-priority",
  "Pflichtteilsrang von Eltern und entfernteren Abkömmlingen nach § 2309 BGB",Examples.cases⟩

end GermanLegalLean.BGB.CompulsorySharePriority
