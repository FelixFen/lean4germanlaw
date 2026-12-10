import GermanLegalLean.Statutes.BGB.InheritanceWaiverFormation
import GermanLegalLean.Statutes.BGB.CompulsoryShareAssessment

namespace GermanLegalLean.BGB.InheritanceWaiverEffects

open CompulsoryShareBasics (EligibleClaimant estateKey fact gap emit)
open CompulsoryShareDeprivation (strictlyBefore)
open InheritanceWaiverFormation (Key Interest FamilyRelation contractSource successionSource shareSource onlyShareSource)
open PerformanceBreach (Occurrence)

abbrev descendantsSource := "bgb.2349.1.full-statutory-waiver-extends-to-descendants-of-descendant-or-collateral-relative"
abbrev contrarySource := "bgb.2349.1.a-contrary-determination-limits-the-extension"
abbrev namedSource := "bgb.2350.1.1.named-beneficiary-waiver-presumed-conditional-on-that-person-becoming-heir"
abbrev familySource := "bgb.2350.2.1.descendant-waiver-presumed-to-benefit-the-enumerated-family"

structure Opening where
  scope : Key
  succession : IntestateSuccession.Context
  event : Occurrence
  materiallyContinuedToTheOpening : Evidence := .unknown
  deriving Repr

def Opening.bound (o : Opening) (r : InheritanceWaiverFormation.Review) : Guard :=
  let c := r.contract
  let a := c.review
  .all [o.succession.death,
    .check "Der konkrete Erbfall, der Verzicht und sein Ausschnitt gehören zur gleichen Person und zum gleichen Nachlass"
      (o.scope == c.key && o.succession.id == a.id && o.succession.estate == a.estate && o.succession.decedent == a.testator &&
        o.succession.asOf == a.asOf && o.event.atTime == o.succession.fallAt && !o.event.name.isEmpty),
    o.event.observed o.succession.asOf "Tatsächlicher Tod im geprüften Verzichtsverhältnis" [successionSource],
    (if c.concluding.established == .yes && o.event.established == .yes && c.concluding.name == o.event.name then
      fact successionSource "Vertragsschluss und Tod sind in der Akte mit derselben Ereigniskennung belegt" .disputed
    else .top),
    strictlyBefore c.concluding o.event successionSource "Der Vertrag ist vor dem konkret zugeordneten Erbfall geschlossen",
    match a.knownOpening with
    | some x =>
      if x.established == .yes && (x.name != o.event.name || x.atTime != o.event.atTime) then
        fact successionSource "Zwei konkret gebundene Angaben zum Tod derselben Person stehen in dieser Akte im Widerspruch" .disputed
      else if x.established == .disputed then fact successionSource "Der zuerst dokumentierte Todesbeleg für diesen Vertrag ist streitig" .disputed
      else .top
    | none => .top]

def Opening.stillApplies (o : Opening) (r : InheritanceWaiverFormation.Review) : Guard := .all [o.bound r,
  fact successionSource "Der genau bezeichnete Vertrag wurde im individuell geprüften Umfang bis zum Erbfall wirksam aufrechterhalten"
    o.materiallyContinuedToTheOpening]

structure NamedBenefit where
  waiver : Key
  beneficiary : String
  presumedBenefitExtent : String
  legalInterpretationHasAnUnresolvedCondition : Evidence := .unknown
  deriving Repr

def NamedBenefit.presumption (b : NamedBenefit) (r : InheritanceWaiverFormation.Review) : Guard := .all [
  r.ordinaryWaiver .statutoryInheritance,
  .check "Die konkrete Zuwendung zugunsten einer anderen Person ist genau diesem Verzicht und Ausschnitt zugeordnet"
    (b.waiver == r.contract.key && !b.beneficiary.isEmpty && !b.presumedBenefitExtent.isEmpty &&
      b.beneficiary != r.contract.party && b.beneficiary != r.contract.review.testator),
  fact namedSource "Nach der rechtlich ausgeführten Auslegung verbleibt der Zweifel, ob der Verzicht nur beim Erbenwerden dieses konkret Benannten gelten soll"
    b.legalInterpretationHasAnUnresolvedCondition]

inductive HeirshipBasis where
  | statutory (scope : String) (actuallyCalled : Evidence)
  | testamentary (document clause : String) (actuallyCalled : Evidence)
  | noneAfterCompleteReview | unknown | disputed
  deriving Repr

def HeirshipBasis.operative (h : HeirshipBasis) : Guard := match h with
  | .statutory scope e => .all [
      .check "Die gesetzliche Erbenposition ist im konkret geprüften Umfang bezeichnet" !scope.isEmpty,
      fact namedSource "Der konkret Begünstigte ist im geprüften Fall gesetzlicher Erbe geworden" e]
  | .testamentary form clause e => .all [
      .check "Die für die konkrete Person eingetretene testamentarische Berufung ist bezeichnet" (!form.isEmpty && !clause.isEmpty),
      fact namedSource "Der konkret Begünstigte ist durch die bezeichnete Verfügung im geprüften Fall tatsächlich Erbe geworden" e]
  | .noneAfterCompleteReview => .bottom
  | .unknown => gap namedSource "Tatsächliches Erbenwerden der genau benannten Person ist rechtlich ermittelt"
  | .disputed => fact namedSource "Die tatsächliche Erbenstellung der genau benannten Person ist streitig" .disputed

inductive Independence where
  | independentlyEstablished (sourceExplanation : String) (doesNotRequireAssumingThisWaiversEffect : Evidence)
  | circularOrOpen | disputed
  deriving Repr

def Independence.checked (i : Independence) (src : String) : Guard := match i with
  | .independentlyEstablished explanation e => .all [
      .check "Für die netzbezogene Auslegungsprüfung ist eine eigenständige Grundlage angegeben" !explanation.isEmpty,
      fact src "Der Prüfweg setzt nicht als gegeben voraus, dass genau der bedingte Verzicht bereits wirkt" e]
  | .circularOrOpen => gap src "Der eingegebene Erbgang hängt von der noch zu klärenden Wirksamkeit dieses Verzichts ab"
  | .disputed => fact src "Die selbständige Grundlage des ermittelten Erbgangs ist streitig" .disputed

structure NamedHeirship where
  waiver : Key
  opening : String
  namedPerson : String
  extent : String
  basis : HeirshipBasis
  legalBasisIndependence : Independence
  deriving Repr

def NamedHeirship.fulfils (f : NamedHeirship) (b : NamedBenefit) (r : InheritanceWaiverFormation.Review) (o : Opening) : Guard :=
  if f.waiver != r.contract.key || f.opening != o.event.name || f.namedPerson != b.beneficiary || f.extent != b.presumedBenefitExtent then
    gap namedSource "Die Erbenstellung gerade der benannten Person ist im genau zugeordneten Nachlass und Umfang festgestellt"
  else .all [b.presumption r,o.bound r,f.legalBasisIndependence.checked namedSource,f.basis.operative]

inductive GroupRole where
  | otherDescendant (legallyThisTestatorsDescendant : Evidence)
  | spouse (isTheTestatorsSpouse : Evidence)
  | lifePartner (hasTheLegallyRelevantRelationship : Evidence)
  | outside | unknown | disputed
  deriving Repr

def GroupRole.covered : GroupRole → Guard
  | .otherDescendant e => fact familySource "Die im geprüften Umfang tatsächlich begünstigte Person ist ein anderer Abkömmling des Erblassers" e
  | .spouse e => fact familySource "Die tatsächlich begünstigte Person ist der Ehegatte des Erblassers" e
  | .lifePartner e => fact familySource "Die tatsächlich begünstigte Person ist der Lebenspartner des Erblassers" e
  | .outside => .bottom
  | .unknown => gap familySource "Der konkret Begünstigte gehört im beurteilten Umfang zu dem gesetzlich bezeichneten Personenkreis"
  | .disputed => fact familySource "Die rechtliche Zugehörigkeit zum konkret begünstigten Personenkreis ist streitig" .disputed

structure FamilyBenefit where
  waiver : Key
  opening : String
  person : String
  effect : String
  role : GroupRole
  doubtWhetherThisWaiverCanBenefitSomeoneElse : Evidence := .unknown
  legallyBenefitsTheSelectedPerson : Evidence := .unknown
  independent : Independence := .circularOrOpen
  deriving Repr

def FamilyBenefit.presumption (b : FamilyBenefit) (r : InheritanceWaiverFormation.Review) : Guard := .all [
  r.ordinaryWaiver .statutoryInheritance,
  (match r.family with
   | some f => match f.relation with
     | .descendant .. => .top
     | .unknown => gap familySource "Der konkret Verzichtende ist rechtlich selbst Abkömmling des Erblassers"
     | .disputed => fact familySource "Abkömmlingsstellung der Verzichtenden ist streitig" .disputed
     | _ => .bottom
   | none => gap familySource "Abstammung der konkret Verzichtenden vom Erblasser ist festgestellt"),
  .check "Die Auslegung betrifft gerade die Vereinbarung der für dieses Erbrecht Verzichtenden" (b.waiver == r.contract.key),
  fact familySource "Nach der maßgeblichen Auslegung verbleibt Zweifel, ob der Verzicht außerhalb des gesetzlichen Familienkreises wirken soll"
    b.doubtWhetherThisWaiverCanBenefitSomeoneElse]

def FamilyBenefit.fulfils (b : FamilyBenefit) (r : InheritanceWaiverFormation.Review) (o : Opening) : Guard := .all [
  b.presumption r,o.bound r,
  .check "Die konkret begünstigte Person und der tatsächliche Vorteil sind für genau diesen Erbfall und Ausschnitt bezeichnet"
    (b.opening == o.event.name && !b.person.isEmpty && b.person != r.contract.party && b.person != r.contract.review.testator && !b.effect.isEmpty),
  b.role.covered,b.independent.checked familySource,
  fact familySource "Der rechtlich beurteilte Vorteil aus dem konkreten Wegfall betrifft gerade die bezeichnete begünstigte Person"
    b.legallyBenefitsTheSelectedPerson]

inductive Conditions where
  | express (scope : Key) (opening : String) (directApplicationAtOpeningInThisScope : Evidence)
  | named (benefit : NamedBenefit) (status : NamedHeirship)
  | family (benefit : FamilyBenefit)
  | both (named : NamedBenefit) (actual : NamedHeirship) (family : FamilyBenefit)
      (legallyBothRequirementsApplyForThisExactCase : Evidence)
  | unknown | disputed
  deriving Repr

def Conditions.operative (c : Conditions) (r : InheritanceWaiverFormation.Review) (o : Opening) : Guard :=
  match c with
  | .express scope event proved => .all [o.bound r,
      .check "Die eindeutige Vertragsauslegung gilt für diesen Vertrag, Erbfall und Erwerbsausschnitt"
        (scope == r.contract.key && event == o.event.name),
      fact successionSource "Der nach der feststehenden Auslegung für diesen Fall zugeschnittene Vertragsinhalt erfasst genau den konkret geprüften Erbfall"
        proved]
  | .named b h => h.fulfils b r o
  | .family b => b.fulfils r o
  | .both b h f considered => .all [h.fulfils b r o,f.fulfils r o,
      fact familySource "Die beiden gesetzlich beschriebenen Bedingungen sind im vorliegenden Vertrag nach seiner konkret geprüften Bedeutung zusammen einschlägig"
        considered]
  | .unknown => gap successionSource "Geltungsbedingungen des konkret bezeichneten Verzichts sind durch Auslegung bestimmt"
  | .disputed => fact successionSource "Geltungsbedingungen dieser Vereinbarung sind streitig" .disputed

inductive ExtensionTerm where
  | noContraryAgreementAfterReview | explicitlyIncludes | explicitlyIncludesEntireLegalInterest
  | expresslyExcludes | unknown | disputed
  deriving Repr

def ExtensionTerm.defaultRule : ExtensionTerm → Guard
  | .noContraryAgreementAfterReview | .explicitlyIncludes | .explicitlyIncludesEntireLegalInterest => .top
  | .expresslyExcludes => .bottom
  | .unknown => gap contrarySource "Ob etwas Abweichendes für genau diesen Abkömmling bestimmt wurde, ist rechtlich geprüft"
  | .disputed => fact contrarySource "Die möglichen abweichenden Bedingungen über die Erstreckung sind streitig" .disputed

def ExtensionTerm.coversEntireLegalInterest : ExtensionTerm → Bool
  | .noContraryAgreementAfterReview | .explicitlyIncludesEntireLegalInterest => true
  | _ => false

structure DescendantExtension where
  waiver : Key
  opening : String
  descendant : String
  degreeFromWaivingParty : Nat
  claimedScope : String
  legallyDescendedFromWaivingParty : Evidence := .unknown
  terms : ExtensionTerm := .unknown
  deriving Repr

def DescendantExtension.bound (d : DescendantExtension) (r : InheritanceWaiverFormation.Review) (o : Opening) : Guard := .all [
  o.bound r,
  .check "Tatsächlich geprüfter Abkömmling und betroffener Ausschnitt sind demselben Verzicht und Erbfall zugeordnet"
    (d.waiver == r.contract.key && d.opening == o.event.name && !d.descendant.isEmpty &&
      d.descendant != r.contract.party && d.descendant != r.contract.review.testator && 0 < d.degreeFromWaivingParty && !d.claimedScope.isEmpty),
  fact descendantsSource "Der konkret benannte Abkömmling stammt rechtlich von genau der verzichtenden Person ab"
    d.legallyDescendedFromWaivingParty,
  match r.family with
  | some relation => .all [relation.eligible r.contract.key,relation.relation.extendsToDescendants]
  | none => gap descendantsSource "Die rechtlich erhebliche Stellung des Verzichtenden als Abkömmling oder Seitenverwandter ist festgestellt"]

def DescendantExtension.ordinaryWaiver (d : DescendantExtension) (r : InheritanceWaiverFormation.Review) (o : Opening) : Guard := .all [
  d.bound r o,.check "Unmittelbare Anwendung des § 2349 betrifft diesen Verzicht auf gesetzliches Erbrecht"
    (r.contract.interest == .statutoryInheritance),d.terms.defaultRule]

structure Review where
  agreement : InheritanceWaiverFormation.Review
  opening : Opening
  terms : Conditions
  descendant : Option DescendantExtension := none

def Review.operativeFor (r : Review) (kind : Interest) : Guard := .all [r.agreement.ordinaryWaiver kind,
  r.opening.stillApplies r.agreement,r.terms.operative r.agreement r.opening]

def Review.waivesStatutoryInheritance (r : Review) : Guard := r.operativeFor .statutoryInheritance

def Review.waivesCompulsoryShare (r : Review) : Guard := .any [r.waivesStatutoryInheritance,r.operativeFor .compulsoryShare]

def Review.extends (r : Review) (d : DescendantExtension) : Guard :=
  .all [r.waivesStatutoryInheritance,d.ordinaryWaiver r.agreement r.opening]

private def Review.entireExtension (r : Review) (person : String) : Bool :=
  r.descendant.any fun d => d.descendant == person && d.terms.coversEntireLegalInterest && (r.extends d).established

def Review.updateClaimant (r : Review) (a : EligibleClaimant) : Option EligibleClaimant :=
  if estateKey r.opening.succession != a.key.estate then none
  else
    let original := r.agreement.contract.party == a.beneficiary.id && r.waivesCompulsoryShare.established
    let withinExtension := r.entireExtension a.beneficiary.id
    if original || withinExtension then some {a with
      legallyEffectiveWaiverUnder2346 := if a.legallyEffectiveWaiverUnder2346 == .no ||
        a.legallyEffectiveWaiverUnder2346 == .disputed then .disputed else .yes}
    else none

def Review.exclusionForQuota (r : Review) (person : String) : Option CompulsoryShareAssessment.ContractualWaiver :=
  let c := r.agreement.contract
  let affected := (person == c.party && r.waivesStatutoryInheritance.established) || r.entireExtension person
  if affected then some ⟨estateKey r.opening.succession,person,c.document,c.concluding,.yes⟩ else none

def Review.namedPresumption (r : Review) : Guard := match r.terms with
  | .named b _ | .both b .. => b.presumption r.agreement
  | .express .. | .family _ => .bottom
  | .unknown => gap namedSource "Anhand konkreter Auslegung festgestellter Zweifel und Begünstigter sind ermittelt"
  | .disputed => fact namedSource "Benannte Begünstigung oder Auslegungszweifel sind für genau diesen Verzicht streitig" .disputed

def Review.familyPresumption (r : Review) : Guard := match r.terms with
  | .family f | .both _ _ f _ => f.presumption r.agreement
  | .express .. | .named .. => .bottom
  | .unknown => gap familySource "Auslegungszweifel über den konkreten rechtlichen Familienvorteil ist festgestellt"
  | .disputed => fact familySource "Auslegungszweifel über den konkreten rechtlichen Familienvorteil ist streitig" .disputed

def Review.findings (r : Review) : List (Branch String) :=
  let c := r.agreement.contract
  let subject := c.review.estate ++ " · " ++ c.document ++ " · " ++ c.party ++ " · " ++ c.interest.label
  let time := some r.opening.event.atTime
  let descendant := r.descendant.elim "Betroffener Abkömmling" (fun d => d.descendant ++ " · " ++ d.claimedScope)
  r.agreement.findings ++
  [emit "2346-waiver-excludes-the-person-from-statutory-inheritance" subject
    "Der konkret festgestellte Verzicht schließt diese Person im geprüften gesetzlichen Erbrecht so aus, als ob sie den Erbfall nicht erlebt hätte."
    successionSource r.waivesStatutoryInheritance time,
   emit "2346-waiver-precludes-the-compulsory-share" subject
    "Der für diese Person wirksame Verzicht erfasst im konkret geschuldeten Umfang das Pflichtteilsrecht."
    shareSource r.waivesStatutoryInheritance time,
   emit "2346-limited-waiver-precludes-the-specified-compulsory-share" subject
    "Der im konkreten Umfang ausschließlich vereinbarte Pflichtteilsverzicht erfasst genau dieses Pflichtteilsrecht."
    onlyShareSource (r.operativeFor .compulsoryShare) time,
   emit "2349-waiver-extends-to-the-specific-descendant" (subject ++ " · " ++ descendant)
    "Der konkret wirksame volle Erbverzicht erstreckt sich im geprüften Umfang auf diesen rechtlich festgestellten Abkömmling des Verzichtenden."
    descendantsSource (r.descendant.elim (gap descendantsSource "Der von einer möglichen Erstreckung betroffene Abkömmling ist bezeichnet") (r.extends ·)) time,
   emit "2349-contrary-contractual-term-excludes-extension-to-this-descendant" (subject ++ " · " ++ descendant)
    "Die wirksam bestimmte Ausnahme erfasst gerade diesen Abkömmling. Der gesetzliche Erstreckungszweig wird in diesem Ausschnitt verdrängt."
    contrarySource (r.descendant.elim (gap contrarySource "Die Vereinbarung über eine von der Erstreckung abweichende Bestimmung ist zugeordnet") (fun d => .all [
      r.waivesStatutoryInheritance,d.bound r.agreement r.opening,
      match d.terms with
      | .expresslyExcludes => .top
      | .noContraryAgreementAfterReview | .explicitlyIncludes | .explicitlyIncludesEntireLegalInterest => .bottom
      | .unknown => gap contrarySource "Eine konkret abweichende Bestimmung ist für diesen Abkömmling ausgewertet"
      | .disputed => fact contrarySource "Die konkrete abweichende Bestimmung ist streitig" .disputed])) time,
   emit "2350-waiver-in-favour-of-named-beneficiary-presumed-conditioned-on-that-person-inheriting" subject
    "Für den genau bezeichneten Vertrag und Begünstigten gilt im dokumentierten Zweifel die Auslegung, dass der Verzicht nur beim Erbenwerden dieser Person gelten soll."
    namedSource r.namedPresumption none,
   emit "2350-descendants-waiver-presumed-to-benefit-the-specified-family-members" subject
    "Für die konkret verzichtende Person aus der Nachkommenschaft gilt im dokumentierten Zweifel die Auslegung, dass ihr Verzicht nur zugunsten der anderen Abkömmlinge, des Ehegatten oder Lebenspartners wirken soll."
    familySource r.familyPresumption none]

namespace Examples

open InheritanceWaiverFormation.Examples (overview initial agreement makeReview party)
def death : Occurrence := ⟨"Später belegter Tod DT79",371,.yes⟩
def succession : IntestateSuccession.Context := ⟨overview.id,"Gesetzlicher Vergleich und gezielt begünstigte Person",overview.testator,
  overview.estate,death.atTime,overview.asOf,.yes,.yes,.yes⟩
def effectOf (waiver : InheritanceWaiverFormation.Review) : Review :=
  let key := waiver.contract.key
  ⟨waiver,⟨key,succession,death,.yes⟩,.express key death.name .yes,none⟩
def full : Review := effectOf initial
def nephew := "David Link"
def extension (r : Review) : DescendantExtension :=
  ⟨r.agreement.contract.key,death.name,nephew,1,"Erwerb im gesetzlich zugeordneten Stamm",.yes,.noContraryAgreementAfterReview⟩
def withinFamily : Review := {full with descendant := some (extension full)}
private def contrary : Review := {full with descendant := some {extension full with terms := .expresslyExcludes}}
private def restricted : Review := {full with descendant := some {extension full with terms := .explicitlyIncludes}}
private def collateral : Review :=
  let side := effectOf (makeReview (agreement "Seitenverwandtschaft V42" .statutoryInheritance) (.collateral 2 .yes))
  {side with descendant := some (extension side)}
private def spouse : Review :=
  let side := effectOf (makeReview (agreement "Ehepartnervertrag V68" .statutoryInheritance) (.spouse "E91" .yes))
  {side with descendant := some (extension side)}
private def solely : Review :=
  let side := effectOf (makeReview (agreement "Pflichtteilsvereinbarung V49" .compulsoryShare))
  {side with descendant := some (extension side)}

private def named : NamedBenefit := ⟨initial.contract.key,"Jens Link","Gesetzlicher Stamm und Einsetzung R84",.yes⟩
private def independent : Independence := .independentlyEstablished "Getrennt geprüfter Berufungsgrund der anderen Person" .yes
private def actual : NamedHeirship := ⟨initial.contract.key,death.name,named.beneficiary,named.presumedBenefitExtent,
  .testamentary "Testament Z67" "Klausel H84" .yes,independent⟩
private def forJens : Review := {full with terms := .named named actual}
private def noNamedHeir : Review := {full with terms := .named named {actual with basis := .noneAfterCompleteReview}}
private def noIndependentHeir : Review := {full with terms := .named named {actual with legalBasisIndependence := .circularOrOpen}}
private def wrongHeir : Review := {full with terms := .named named {actual with namedPerson := "Andere Erbin"}}
private def familyStatus : FamilyBenefit := ⟨initial.contract.key,death.name,"Eva Link","Zuteilung an Eva in Stamm F24",
  .otherDescendant .yes,.yes,.yes,independent⟩
private def forEva : Review := {full with terms := .family familyStatus}
private def outside : Review := {full with terms := .family {familyStatus with role := .outside}}
private def disputedInterpretation : Review := {full with terms := .disputed}
private def unspecifiedDeath : Review := {forJens with opening.event.established := .no}
private def claimant : EligibleClaimant := ⟨succession,⟨party,{atFall := .living}⟩,.descendant 1 .yes,.no,.unknown,.no⟩
private def knownExcludedForQuota (r : Review) (person : String) : Bool :=
  let a := r.exclusionForQuota person
  let c : CompulsoryShareAssessment.Candidate := ⟨estateKey succession,person,.yes,.unaffected .yes,
    a.elim .unknown .proven⟩
  (c.waiverApplies claimant).established

set_option maxHeartbeats 70000000
set_option maxRecDepth 18000

theorem full_waiver_and_sole_compulsory_share_waiver_have_distinct_effects_at_the_same_opening :
    full.waivesStatutoryInheritance.established &&
    solely.waivesStatutoryInheritance.established false && solely.waivesCompulsoryShare.established &&
    knownExcludedForQuota full party && !(solely.exclusionForQuota party).isSome := by decide +kernel

theorem section2349_extends_the_identified_full_waiver_subject_to_a_contrary_term :
    (withinFamily.extends (extension withinFamily)).established &&
    (contrary.extends {extension contrary with terms := .expresslyExcludes}).established false &&
    (collateral.extends (extension collateral)).established && (spouse.extends (extension spouse)).established false &&
    (restricted.extends {extension restricted with terms := .explicitlyIncludes}).established &&
    (restricted.exclusionForQuota nephew).isNone := by decide +kernel

theorem the_named_and_family_defaults_use_the_bound_operative_event_and_a_distinct_proven_basis :
    forJens.waivesStatutoryInheritance.established && noNamedHeir.waivesStatutoryInheritance.established false &&
    !noIndependentHeir.waivesStatutoryInheritance.established && !noIndependentHeir.waivesStatutoryInheritance.established false &&
    forEva.waivesStatutoryInheritance.established && outside.waivesStatutoryInheritance.established false := by decide +kernel

private def row (id description : String) (r : Review) : PackageCase :=
  ⟨"IWEF-" ++ id,description,r.findings,some r.opening.succession.asOf,[],
    ["Die Bestands- und Auslegungsakte gehören zum konkret bezeichneten Verzichtsvertrag. Der tatsächliche Erbfall sowie etwaige Bedingungen werden gesondert geprüft."]⟩

def cases : List PackageCase := [
  row "FULL-STATUTORY-WAIVER-AT-DEATH" "Der volle notariell vereinbarte Verzicht besteht beim belegten Erbfall. Er wirkt auf die gesetzliche Erbenstellung und den Pflichtteil." full,
  row "ONLY-COMPULSORY-SHARE-AT-DEATH" "Die wirksame Vereinbarung erfasst beim maßgeblichen Erbfall nur das Pflichtteilsrecht." solely,
  row "DEFAULT-EXTENSION-TO-OWN-CHILD" "Die Tochter und ihr eigenes rechtliches Kind sind in der Erbakte zugeordnet. Für diesen Ausschnitt wurde keine abweichende Bestimmung festgestellt." withinFamily,
  row "CONTRARY-TERM-FOR-THE-IDENTIFIED-CHILD" "Die Parteien nehmen in wirksamer Auslegung genau das Kind der verzichtenden Tochter aus." contrary,
  row "EXTENSION-TO-A-CERTAIN-PART-ONLY" "Die Parteien beziehen das Kind der verzichtenden Tochter ausdrücklich in einen Teil ein. Eine vollständige Nichtzählung in der Pflichtteilsquote ist deshalb nicht belegt." restricted,
  row "EXTENSION-FROM-COLLATERAL-RELATIVE" "Die Seitenverwandte verzichtet voll. Für ihr konkret bezeichnetes Kind liegt keine abweichende Bestimmung vor." collateral,
  row "SPOUSAL-WAIVER-WITH-OWN-CHILD" "Der Verzicht des Ehegatten ist wirksam. Die Abstammung eines betroffenen Kindes allein eröffnet den Zweig des § 2349 nicht." spouse,
  row "NAMED-BENEFICIARY-REALLY-INHERITS" "Die auslegungsbedürftige Vereinbarung begünstigt Jens. Ein getrennt belegtes Testament macht ihn tatsächlich zum Erben." forJens,
  row "NAMED-BENEFICIARY-DOES-NOT-INHERIT" "Nach vollständiger Aktenprüfung ist Jens im konkreten Erbfall kein Erbe geworden. Die Auslegung des Verzichts gilt weiter." noNamedHeir,
  row "CIRCULAR-CLAIM-OF-HEIRSHIP-REMAINS-OPEN" "Die eingegebene Stellung von Jens ergäbe sich allein unter der vorausgesetzten Wirkung des Verzichts." noIndependentHeir,
  row "DIFFERENT-PERSON-INHERITS" "Die genau geprüfte Akte weist eine andere Person aus. Jens' eigene tatsächliche Stellung bleibt offen." wrongHeir,
  row "DESCENDANT-REALLY-BENEFITS" "Der rechtlich zugeordnete Vorteil trifft nach der Auslegung die andere Tochter Eva." forEva,
  row "FAMILY-CONDITION-EXCLUDES-OUTSIDER" "Der Vorteil trifft eine konkret geprüfte Person außerhalb des § 2350 Abs. 2 genannten Kreises." outside,
  row "DISPUTED-INTERPRETATION" "Die Akte enthält gegensätzliche Deutungen der auf den konkreten Verzicht anwendbaren Bedingungen." disputedInterpretation,
  row "INTERPRETATION-SURVIVES-UNCONFIRMED-DEATH" "Die Regel zur benannten Begünstigung ist auslegungsrelevant, obwohl der angebliche Erbfall ausdrücklich nicht bestätigt wird." unspecifiedDeath]

end Examples

def package : Package := ⟨"inheritance-waiver-effects","Erb- und Pflichtteilsverzicht, Erstreckung und gesetzliche Auslegungsregeln",Examples.cases⟩

end GermanLegalLean.BGB.InheritanceWaiverEffects
