import GermanLegalLean.Statutes.BGB.JointTestamentMutualAppointment
import GermanLegalLean.Statutes.BGB.TestamentRevocationSequence

namespace GermanLegalLean.BGB.JointTestamentInterdependence

open JointTestamentForms (JointInstrument Originator)
open JointTestamentMutualAppointment (Interpretation)
open TestamentRevocationSequence (SubsequentRevocation)
open InheritanceAcceptance (Observed)
open PerformanceBreach (Occurrence)
open TestamentaryDesignations (Will)

abbrev effectSource := "bgb.2270.1.1.nullity-or-revocation-of-one-interdependent-disposition-invalidates-the-other"
abbrev presumptionSource := "bgb.2270.2.1.presumed-interdependence-in-qualified-mutual-or-survivor-benefits"
abbrev scopeSource := "bgb.2270.3.1.limits-interdependence-effects-to-four-types-of-disposition"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def emit (id subject outcome source : String) (g : Guard) (t : Option Tick := none) : Branch String :=
  ⟨id,[source],subject,outcome,g,if g.established then t else none⟩

inductive Kind where
  | heirAppointment | legacy | charge | choiceOfSuccessionLaw
  | other | unknown | disputed
  deriving Repr

def Kind.within (k : Kind) : Guard :=
  match k with
  | .heirAppointment | .legacy | .charge | .choiceOfSuccessionLaw => .top
  | .other => .bottom
  | .unknown => gap scopeSource "Der Typ der konkret geprüften letztwilligen Verfügung ist eingeordnet"
  | .disputed => fact scopeSource "Rechtlicher Typ der konkreten Verfügung ist streitig" .disputed

structure Benefit where
  recipient : String
  dispositionGivesLegalBenefitToThisPerson : Evidence := .unknown
  deriving Repr

structure Disposition where
  testament : String
  clause : String
  author : String
  actualKind : Kind
  isThisPersonsOwnDispositionInJointWill : Evidence := .unknown
  benefit : Option Benefit := none
  deriving Repr

def Disposition.bound (d : Disposition) (j : JointInstrument) (who : Originator) (source : String) : Guard := .all [
  .check "Die Verfügung wird vom konkret bezeichneten Urheber in demselben gemeinschaftlichen Testament getroffen"
    (d.testament == j.subject && d.author == (j.part who).will.testator && !d.clause.isEmpty),
  fact source "Die bezeichnete Klausel stammt von dieser Person und ist Teil des bezeichneten Testaments"
    d.isThisPersonsOwnDispositionInJointWill]

def Disposition.benefits (d : Disposition) (expected source : String) : Guard :=
  match d.benefit with
  | none => gap source "Die konkret bedachte Person dieser Verfügung ist festgestellt"
  | some benefit => .all [
    .check "Die aus der konkret bezeichneten Verfügung bedachte Person entspricht dem geprüften Tatbestand"
      (!benefit.recipient.isEmpty && expected == benefit.recipient),
    fact source "Diese Verfügung wendet der bezeichneten Person tatsächlich etwas zu"
      benefit.dispositionGivesLegalBenefitToThisPerson]

structure DispositionPair where
  joint : JointInstrument
  first : Disposition
  second : Disposition
  deriving Repr

def DispositionPair.side (p : DispositionPair) : Originator → Disposition
  | .first => p.first
  | .second => p.second

def DispositionPair.bound (p : DispositionPair) (source : String) : Guard :=
  .all [p.joint.qualified source,p.first.bound p.joint .first source,p.second.bound p.joint .second source]

def DispositionPair.covered (p : DispositionPair) : Guard :=
  .all [p.bound scopeSource,p.first.actualKind.within,p.second.actualKind.within]

inductive PersonalTie where
  | related (relationshipEstablished : Evidence)
  | otherwiseClose (legallyRelevantClosenessEstablished : Evidence)
  | noTieAfterReview | unknown | disputed
  deriving Repr

def PersonalTie.qualifies (tie : PersonalTie) : Guard :=
  match tie with
  | .related e => fact presumptionSource "Die bezeichnete Person ist mit dem anderen Ehegatten verwandt" e
  | .otherwiseClose e => fact presumptionSource "Die bezeichnete Person steht dem anderen Ehegatten im maßgeblichen Sinne sonst nahe" e
  | .noTieAfterReview => .bottom
  | .unknown => gap presumptionSource "Verwandtschaft oder rechtlich einschlägiges persönliches Nahestehen ist geprüft"
  | .disputed => fact presumptionSource "Einschlägige Nähe zum Ehegatten ist streitig" .disputed

structure SurvivorBenefit where
  firstDonor : Originator
  survivalClause : String
  thirdRecipient : String
  closeTo : String
  forSurvivalOfInitialBeneficiary : Evidence := .unknown
  tie : PersonalTie
  deriving Repr

def SurvivorBenefit.qualifies (s : SurvivorBenefit) (p : DispositionPair) : Guard :=
  let donor := p.side s.firstDonor
  let donee := p.side s.firstDonor.other
  .all [
    donor.benefits donee.author presumptionSource,
    .check "Überlebensverfügung und Nahestehen stehen in der Richtung der zuerst zuwendenden anderen Person"
      (s.survivalClause == donee.clause && s.closeTo == donor.author &&
        s.thirdRecipient != donor.author && s.thirdRecipient != donee.author),
    donee.benefits s.thirdRecipient presumptionSource,
    fact presumptionSource "Die Verfügung für die andere begünstigte Person ist für den Überlebensfall des zunächst bedachten Ehegatten getroffen"
      s.forSurvivalOfInitialBeneficiary,
    s.tie.qualifies]

inductive PresumptionCase where
  | mutualBenefits
  | benefitForSurvivingSpouseAndRelatedPerson (case : SurvivorBenefit)
  deriving Repr

def PresumptionCase.establishedFor (c : PresumptionCase) (p : DispositionPair) : Guard :=
  match c with
  | .mutualBenefits => .all [
    p.first.benefits p.second.author presumptionSource,p.second.benefits p.first.author presumptionSource]
  | .benefitForSurvivingSpouseAndRelatedPerson reviewed => reviewed.qualifies p

inductive LinkEvidence where
  | dependencyEstablished (oneWouldNotHaveBeenMadeWithoutTheOther : Evidence)
  | assessmentUsesPresumption (sourceCase : PresumptionCase) (interpretation : Interpretation)
  | unknown | disputed
  deriving Repr

structure Interdependence where
  pair : DispositionPair
  proof : LinkEvidence := .unknown
  deriving Repr

def Interdependence.presumed (j : Interdependence) : Guard := .all [j.pair.covered,j.pair.bound presumptionSource,
  match j.proof with
  | .assessmentUsesPresumption c d => .all [c.establishedFor j.pair,d.permitsFallback presumptionSource]
  | .dependencyEstablished _ => .bottom
  | .unknown => gap presumptionSource "Verfügungen und rechtlich erhebliche Zweifelslage für die Vermutung sind festgestellt"
  | .disputed => fact presumptionSource "Gesetzliche Vermutung oder ihre tatsächlichen Voraussetzungen sind streitig" .disputed]

def Interdependence.relation (j : Interdependence) : Guard :=
  match j.proof with
  | .assessmentUsesPresumption _ _ => j.presumed
  | .dependencyEstablished e => .all [j.pair.bound effectSource,
    fact effectSource "Die konkret bezeichnete Verfügung eines Ehegatten wäre ohne die bezeichnete Verfügung des anderen nicht getroffen worden" e]
  | .unknown => .all [j.pair.bound effectSource,gap effectSource "Rechtlich erhebliche Abhängigkeit der beiden bezeichneten Verfügungen"]
  | .disputed => .all [j.pair.bound effectSource,fact effectSource "Rechtlich erhebliche Abhängigkeit der beiden Verfügungen ist streitig" .disputed]

structure NullityWitness where
  will : Will
  clause : String
  assessed : Occurrence
  thisDispositionIsVoid : Evidence := .unknown
  deriving Repr

def NullityWitness.applies (w : NullityWitness) (j : Interdependence) (who : Originator) : Guard :=
  let testator := (j.pair.joint.part who).will
  let clause := j.pair.side who
  .all [j.pair.joint.sameSubmission w.will (j.pair.joint.part who) effectSource,
    .check "Nichtigkeitsbeleg ist der konkret bezeichneten Verfügung zugeordnet"
      (w.clause == clause.clause && !w.assessed.name.isEmpty),
    w.assessed.observed j.pair.joint.asOf "Nichtigkeit ist für die bezeichnete Verfügung im Bewertungsstand untersucht" [effectSource],
    (match testator.executed.time with
     | some stamp => .check "Die Prüfung bezieht sich auf eine im Bewertungszeitraum errichtete Verfügung" (stamp ≤ w.assessed.atTime)
     | none => gap effectSource "Die geprüfte Nichtigkeit ist zur Zeit der Errichtung geordnet"),
    fact effectSource "Genau diese eine Verfügung ist nichtig" w.thisDispositionIsVoid]

structure SpecialRevocation where
  instrument : Will
  clause : String
  opposingClause : String
  opposingPerson : String
  marriageOrPartnership : String
  event : Occurrence
  verifiedSpecificProcedure : Evidence := .unknown
  deriving Repr

inductive Episode where
  | nullity (r : NullityWitness)
  | revocation (r : SubsequentRevocation)
  | specialRevocation (r : SpecialRevocation)
  | unknown | disputed
  deriving Repr

def DispositionPair.completedBeforeRevocation (p : DispositionPair) (time : Tick) : Guard :=
  match p.joint.first.will.executed.time,p.joint.second.will.executed.time with
  | some first,some second =>
    let completed := max first second
    if completed == time then gap effectSource
      "Reihenfolge von Vervollständigung des gemeinsamen Verfügungspaars und Widerruf an derselben Zeitmarke"
    else .check "Bei dem bezeichneten Widerruf waren beide konkrete Verfügungen bereits gemeinschaftlich errichtet"
      (completed < time)
  | _,_ => gap effectSource "Beide Errichtungsbeiträge sind zum konkret belegten Widerruf zeitlich zugeordnet"

def SpecialRevocation.applies (r : SpecialRevocation) (j : Interdependence) (who : Originator) : Guard :=
  let paired := j.pair.side who.other
  .all [j.pair.joint.sameSubmission r.instrument (j.pair.joint.part who) effectSource,
    .check "Die Sonderprüfung betrifft genau dieses Verfügungspaar und diese rechtlich beurteilte Beziehung"
      (r.clause == (j.pair.side who).clause && r.opposingClause == paired.clause &&
        r.opposingPerson == paired.author && r.marriageOrPartnership == j.pair.joint.relation && !r.event.name.isEmpty),
    r.event.observed j.pair.joint.asOf "Der konkret bezeichnete wirksame Widerruf ist zeitlich erfasst" [effectSource],
    j.pair.completedBeforeRevocation r.event.atTime,
    fact effectSource "Für genau diese Wechselverfügung ist die rechtliche Wirksamkeit des ausdrücklich bezeichneten Widerrufs nach dem einschlägigen Sonderrecht (§ 2271, bei einer Rücknahme § 2272) festgestellt"
      r.verifiedSpecificProcedure]

def Episode.qualifies (e : Episode) (j : Interdependence) (who : Originator) : Guard :=
  let expected := (j.pair.joint.part who).will
  let relevant := j.pair.side who
  match e with
  | .nullity n => n.applies j who
  | .revocation r => .all [
      r.revokesClause expected relevant.clause effectSource,
      j.pair.completedBeforeRevocation r.time,
      gap effectSource "Der gewöhnlich geprüfte Widerruf benötigt einen eigenen Beleg nach dem einschlägigen Sonderrecht für wechselbezügliche Verfügungen"]
  | .specialRevocation r => r.applies j who
  | .unknown => gap effectSource "Nichtigkeit oder wirksamer Widerruf der konkret verbundenen Verfügung ist festgestellt"
  | .disputed => fact effectSource "Nichtigkeit oder wirksamer Widerruf der konkret verbundenen Verfügung ist streitig" .disputed

def Episode.observedTime : Episode → Option Tick
  | .nullity n => some n.assessed.atTime
  | .revocation r => some r.time
  | .specialRevocation r => some r.event.atTime
  | _ => none

structure Result where
  dependence : Interdependence
  lost : Originator
  episode : Episode := .unknown
  deriving Repr

def Result.otherIneffective (r : Result) : Guard :=
  .all [r.dependence.pair.covered,r.dependence.relation,r.episode.qualifies r.dependence r.lost]

def Result.findings (r : Result) : List (Branch String) :=
  let pair := r.dependence.pair
  let a := pair.side r.lost
  let b := pair.side r.lost.other
  let name (d : Disposition) := d.testament ++ " · " ++ d.author ++ " · " ++ d.clause
  [emit "2270-disposition-pair-is-within-the-four-statutory-types" (name a ++ " ↔ " ++ name b)
    "Beide Verfügungen gehören zu den abschließend bezeichneten Arten, für die eine Wirkung nach § 2270 Absatz 1 vorgesehen ist."
    scopeSource pair.covered,
   emit "2270-statutory-default-assumes-interdependence-in-the-examined-pair" (name a ++ " ↔ " ++ name b)
    "Die Voraussetzungen der Auslegungsregel zur Wechselbezüglichkeit genau dieser beiden Verfügungen sind erfüllt."
    presumptionSource r.dependence.presumed,
   emit "2270-nullity-or-revocation-of-the-linked-disposition-invalidates-the-other" (name b)
    "Die zweite Verfügung ist wegen der festgestellten Nichtigkeit oder des wirksamen Widerrufs ihrer wechselbezüglichen Gegenverfügung unwirksam."
    effectSource r.otherIneffective r.episode.observedTime]

namespace Examples

open TestamentaryDesignations.Execution (Facts)

private def a : Will := ⟨⟨"Wechselbezügliche Akte F13","Wirkungen des Wegfalls einer bestimmten anderen Verfügung",950,.yes⟩,
  "Gemeinschaftliches Testament F18","Sara Stahl",Observed.at 160⟩
private def b : Will := {a with testator := "Luzie Stahl",executed := Observed.at 165}
private def personal (w : Will) : Facts := ⟨w,.yes,.personal w.testator .yes⟩
private def joint : JointInstrument := ⟨personal a,personal b,"Ehe Stahl",.spouses .yes,.yes⟩
private def gives (w : Will) (clause who : String) (kind : Kind) : Disposition :=
  ⟨w.id,clause,w.testator,kind,.yes,some ⟨who,.yes⟩⟩
private def toSpouse := gives a "Erbeinsetzung der zweiten Ehegattin" b.testator .heirAppointment
private def reciprocating := gives b "Erbeinsetzung der ersten Ehegattin" a.testator .heirAppointment
private def reciprocalPair : DispositionPair := ⟨joint,toSpouse,reciprocating⟩
private def evidence : NullityWitness := ⟨a,toSpouse.clause,⟨"Festgestellte Nichtigkeit N76",710,.yes⟩,.yes⟩
private def presumed := LinkEvidence.assessmentUsesPresumption .mutualBenefits (.doubtAfterReview .yes)
private def linked : Result := ⟨⟨reciprocalPair,presumed⟩,.first,.nullity evidence⟩
private def withoutDoubt : Result := {linked with dependence.proof := .assessmentUsesPresumption .mutualBenefits (.settledAfterReview .yes)}
private def unrelated : Result := {linked with dependence.proof := .dependencyEstablished .no}
private def outside : Result := {
  linked with
  dependence.pair.second.actualKind := .other
  dependence.pair.second.clause := "Ernennung der anderen Ehegattin zur Testamentsvollstreckerin" }
private def giftOnSurvival := gives b "Vermächtnis an den Bruder der Erstzuwendenden" "Leif Roth" .legacy
private def beyondSpouse : DispositionPair := {reciprocalPair with second := giftOnSurvival}
private def kin : SurvivorBenefit := ⟨.first,giftOnSurvival.clause,"Leif Roth",a.testator,.yes,.related .yes⟩
private def linkedByKin : Result := ⟨⟨beyondSpouse,.assessmentUsesPresumption
  (.benefitForSurvivingSpouseAndRelatedPerson kin) (.doubtAfterReview .yes)⟩,.first,.nullity evidence⟩
private def towardsWrongSpouse : Result := {linkedByKin with
  dependence.proof := .assessmentUsesPresumption
    (.benefitForSurvivingSpouseAndRelatedPerson {kin with closeTo := b.testator}) (.doubtAfterReview .yes)}
private def revocation : SubsequentRevocation := .externallyAssessed
  ⟨a,.individualDisposition toSpouse.clause .yes,a.testator,⟨"Konkreter wirksamer Widerruf 22",700,.yes⟩,.yes⟩
private def reviewedRevocation (opposite : String) : SpecialRevocation :=
  ⟨a,toSpouse.clause,opposite,b.testator,joint.relation,⟨"Konkreter wirksamer Widerruf 22",700,.yes⟩,.yes⟩
private def choice : Result := {
  linked with
  dependence.pair.second.actualKind := .choiceOfSuccessionLaw
  dependence.pair.second.clause := "Wahl des Erbrechts der eigenen Staatsangehörigkeit"
  dependence.pair.second.benefit := none
  dependence.proof := .dependencyEstablished .yes
  episode := .specialRevocation (reviewedRevocation "Wahl des Erbrechts der eigenen Staatsangehörigkeit") }
private def charge : Result := {
  choice with
  dependence.pair.second.actualKind := .charge
  dependence.pair.second.clause := "Auflage zur Pflege des Familienarchivs"
  episode := .specialRevocation (reviewedRevocation "Auflage zur Pflege des Familienarchivs") }
private def revocationAt (t : Tick) : SpecialRevocation :=
  {reviewedRevocation choice.dependence.pair.second.clause with event := ⟨"Widerruf zu anderer Zeitmarke",t,.yes⟩}
private def premature : Result := {choice with episode := .specialRevocation (revocationAt 162)}
private def generalOnly : Result := {choice with episode := .revocation revocation}
private def differentPair : Result := {choice with episode := .specialRevocation (reviewedRevocation reciprocating.clause)}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 20500
set_option maxHeartbeats 44000000

theorem the_mutual_benefit_default_does_not_replace_an_actual_doubt_or_a_permitted_disposition_type :
    linked.dependence.presumed.established && linked.otherIneffective.established &&
    withoutDoubt.dependence.presumed.established false &&
    unrelated.otherIneffective.established false &&
    outside.dependence.presumed.established false && outside.otherIneffective.established false := by decide

theorem relationship_to_the_original_donor_and_the_survival_clause_are_independent_conditions :
    linkedByKin.dependence.presumed.established && linkedByKin.otherIneffective.established &&
    towardsWrongSpouse.dependence.presumed.established false &&
    ({kin with forSurvivalOfInitialBeneficiary := .no}.qualifies beyondSpouse).established false &&
    openGuard ({kin with tie := .unknown}.qualifies beyondSpouse) &&
    ({kin with tie := .otherwiseClose .yes}.qualifies beyondSpouse).established := by decide

theorem nullity_or_revocation_must_apply_to_exactly_the_paired_disposition :
    linked.otherIneffective.established && choice.otherIneffective.established && charge.otherIneffective.established &&
    ({linked with episode := .nullity {evidence with clause := "Anderes Vermächtnis"}}.otherIneffective).established false &&
    openGuard ({linked with episode := .unknown}.otherIneffective) &&
    premature.otherIneffective.established false &&
    openGuard ({choice with episode := .specialRevocation (revocationAt 165)}.otherIneffective) &&
    ({choice with episode := .revocation (.externallyAssessed
      ⟨a,.individualDisposition "Eigenständige Anordnung" .yes,a.testator,⟨"Widerruf W",703,.yes⟩,.yes⟩)}.otherIneffective).established false := by decide

theorem ordinary_revocation_is_insufficient_and_special_evidence_is_pair_bound :
    (revocation.revokesClause a toSpouse.clause effectSource).established &&
    openGuard generalOnly.otherIneffective && choice.otherIneffective.established &&
    differentPair.otherIneffective.established false := by decide

private def row (id description : String) (r : Result) : PackageCase :=
  ⟨"JTI-" ++ id,description,r.findings,some joint.asOf,[],
    ["Geprüft ist ein konkret bezeichnetes Verfügungspaar. Die Rechtswirkung weiterer Verfügungen oder eines anderen Verbindungspaars ist gesondert zu prüfen."]⟩

def cases : List PackageCase := [
  row "MUTUAL-BENEFITS" "Gegenseitige Erbeinsetzungen wurden unter einem festgestellten Rechtszweifel vorgenommen. Gerade die erste ist nachgewiesen nichtig."
    linked,
  row "CLEAR-INTENT" "Die Auslegung ergibt einen eindeutigen Willen. Die Vermutung wird nicht angewandt."
    withoutDoubt,
  row "NO-DEPENDENCE" "Ein ausdrücklicher Auslegungsbefund ergibt, dass die konkrete Verfügung unabhängig getroffen wurde."
    unrelated,
  row "OUTSIDE-STATUTORY-TYPES" "Die zweite Anordnung kann als Begünstigung gelesen werden, gehört aber nicht zu den vier gesetzlich erfassten Verfügungsarten."
    outside,
  row "SURVIVOR-BENEFIT" "Die bedachte Ehegattin trifft für den Fall ihres Überlebens eine Verfügung zugunsten einer Person, die mit der anderen Ehegattin verwandt ist."
    linkedByKin,
  row "WRONG-RELATION" "Die familiäre Beziehung der dritten Person besteht zur anderen als der ursprünglich zuwendenden Ehegattin."
    towardsWrongSpouse,
  row "LAW-CHOICE" "Eine wechselbezügliche Rechtswahl ist mit genau der rechtswirksam widerrufenen Erbeinsetzung verbunden."
    choice,
  row "CHARGE" "Die Wechselbeziehung ist für eine Auflage zum Familienarchiv und gerade die widerrufene Erbeinsetzung festgestellt."
    charge,
  row "OTHER-CLAUSE-NULL" "Festgestellt nichtig ist ein anderes Vermächtnis. Die tatsächlich verbundene Erbeinsetzung ist davon nicht erfasst."
    {linked with episode := .nullity {evidence with clause := "Anderes Vermächtnis"}},
  row "REVOCATION-BEFORE-SECOND-CONTRIBUTION" "Beim tatsächlichen Widerruf der ersten Verfügung lag der zweite persönliche Beitrag noch nicht vor."
    premature,
  row "REVOCATION-AT-SECOND-CONTRIBUTION" "Widerruf und zweiter Errichtungsbeitrag teilen dieselbe Zeitmarke. Die Reihenfolge ist offen."
    {choice with episode := .specialRevocation (revocationAt 165)},
  row "ORDINARY-REVOCATION-ONLY" "Die gewöhnlichen Widerrufsregeln stützen den konkreten Widerruf. Die Sonderprüfung zur Wechselverfügung steht aus."
    generalOnly,
  row "SPECIAL-REVOCATION-OTHER-PAIR" "Eine rechtlich besondere Widerrufsprüfung betrifft genau dieselbe eigene Anordnung und eine andere Gegenverfügung."
    differentPair,
  row "STATUS-UNRESOLVED" "Die Wechselbezüglichkeit ist begründet. Nichtigkeit oder wirksamer Widerruf der anderen Verfügung ist noch nicht geprüft."
    {linked with episode := .unknown}]

end Examples

def package : Package := ⟨"joint-testament-interdependence",
  "Wechselbezügliche Verfügungen und ihre Unwirksamkeitsfolge nach § 2270 BGB",Examples.cases⟩

end GermanLegalLean.BGB.JointTestamentInterdependence
