import GermanLegalLean.Statutes.BGB.ContinuedCommunityEntry
import GermanLegalLean.Statutes.BGB.CommunityJointTermination
import GermanLegalLean.Statutes.BGB.CompulsoryShareForgiveness
import GermanLegalLean.Statutes.BGB.MarriageAnnulmentProcedure

namespace GermanLegalLean.BGB.ContinuedCommunityExclusion

open FamilySupport ContinuedCommunityEntry
open MarriageImpediments (Key)
open PerformanceBreach (Occurrence)

abbrev dispositionSource := "bgb.1509.1.exclusion-of-continuation-by-testament-against-surviving-spouse"
abbrev marriageSource := "bgb.1509.2.eligible-and-actually-filed-petition-to-annul-marriage"
abbrev analogousSource := "bgb.1509.3.corresponding-application-of-compulsory-share-deprivation"
abbrev fallbackSource := "bgb.1510.1.excluded-continuation-treats-share-under-section-1482"

structure FamilyWill where
  marriage : Key
  agreement : String
  estate : String
  probateCase : String
  maker : String
  document : String
  clause : String
  execution : Occurrence
  form : CompulsoryShareDeprivation.Form
  sameMarriageExistedWhenExecuted : Evidence := .unknown
  executedBeforeDeathWithinSameTick : Evidence := .unknown

def FamilyWill.executionGuard (w : FamilyWill) (d : DeathOfSpouse) (source : String) : Guard := .all [
  d.mark source,
  .check "Letzte Verfügung, konkret bezeichnete Gütergemeinschaft und Nachlass betreffen den zuerst verstorbenen Ehegatten"
    (w.marriage == d.former.marriage && w.agreement == d.former.agreement.contract.id && w.estate == d.estateId &&
      w.maker == d.whoDied && !w.document.isEmpty && !w.clause.isEmpty && !w.execution.name.isEmpty && !w.probateCase.isEmpty),
  w.execution.observed d.assessedAt "Die konkret bezeichnete letztwillige Verfügung wurde errichtet" [source],
  (match d.died.time with
   | some died =>
     if w.execution.atTime == died then fact source "Diese Verfügung wurde innerhalb der Marke noch vor dem Tod errichtet"
       w.executedBeforeDeathWithinSameTick
     else .check "Der Errichtungsakt liegt vor dem konkreten Tod" (w.execution.atTime < died)
   | none => gap source "Errichtungszeit und Todeszeitpunkt sind einander zugeordnet"),
  fact source "Dieselben Personen waren bei der konkret betrachteten Errichtung bereits rechtlich miteinander verheiratet"
    w.sameMarriageExistedWhenExecuted]

def FamilyWill.formGuard (w : FamilyWill) (d : DeathOfSpouse) (source : String) : Guard := .all [
  w.executionGuard d source,
  match w.form with
  | .ordinary r =>
    if r.declaration.will.review.caseId == w.probateCase && r.declaration.will.id == w.document &&
        r.declaration.will.testator == w.maker && r.declaration.will.executed.time == some w.execution.atTime then
      r.capacityAndOrdinaryForm
    else gap source "Der geprüfte Testamentsakt gehört zu dieser Nachlassakte, Urkunde, Person und Errichtung"
  | .anotherTestamentaryForm name doc person act tick checked =>
    if !name.isEmpty && doc == w.document && person == w.maker && act == w.execution.name && tick == w.execution.atTime then
      fact source "Die wirksame Errichtung in der konkret bezeichneten anderen Form letztwilliger Verfügung ist geprüft" checked
    else gap source "Der Nachweis der anderen Form ist an diese konkrete Verfügung und ihren Errichtungsakt gebunden"
  | .notTestamentary => .bottom
  | .unknown => gap source "Die für die konkrete Verfügung rechtlich erforderliche Form und Testierfähigkeit sind geprüft"
  | .disputed => fact source "Die Form oder Wirksamkeit des konkreten Errichtungsakts ist streitig" .disputed]

structure DeprivationBasis where
  record : CompulsoryShareForgiveness.Review

def DeprivationBasis.matches (r : DeprivationBasis) (w : FamilyWill) (d : DeathOfSpouse) (beneficiary : String) : Guard :=
  let t := r.record.claimed
  let m := t.matter
  if t.disposition.document == w.document && t.disposition.clause == w.clause && t.disposition.testator == w.maker &&
      t.disposition.executed.name == w.execution.name && t.disposition.executed.atTime == w.execution.atTime &&
      m.claimant.estate.id == w.probateCase && m.claimant.estate.estate == w.estate && m.claimant.estate.decedent == w.maker &&
      m.claimant.estate.asOf == d.assessedAt && d.died.time == some m.opening.atTime && m.claimant.beneficiary.id == beneficiary then
    .top
  else gap analogousSource "Pflichtteilsgrund, begünstigte oder belastete Person, Errichtung und Erbfall gehören genau zur geprüften Klausel"

def DeprivationBasis.identifiedBeforeExecution (r : DeprivationBasis) (w : FamilyWill)
    (d : DeathOfSpouse) (beneficiary : String) : Guard :=
  let t := r.record.claimed
  .all [r.matches w d beneficiary,t.ground.materiallyAvailable t.matter,
    t.statement.sufficient t.disposition t.matter t.ground]

def DeprivationBasis.unforgiven (r : DeprivationBasis) : Guard :=
  let t := r.record.claimed
  match r.record.file with
  | .noForgiveness n => n.applies t.ground t.matter
  | .forgiveness _ =>
    if r.record.forgivenessOfThisGround.established then .bottom
    else if r.record.forgivenessOfThisGround.gaps.any (·.evidence == .disputed) then
      fact analogousSource "Rechtlich erhebliche Verzeihung gerade dieses Grundes ist streitig" .disputed
    else gap analogousSource "Rechtlich erhebliche Verzeihung ist für den konkret zugeordneten Grund abschließend ermittelt"
  | .unknown => gap analogousSource "Verzeihung des beurteilten Grundes ist bis zum Tod geklärt"
  | .disputed => fact analogousSource "Verzeihung des beurteilten Grundes ist streitig" .disputed

inductive SoleApplicant where
  | administering | other
  deriving Repr

structure MarriagePetition where
  rightReview : MarriageAnnulmentExclusions.GroundReview
  petition : MarriageAnnulmentProcedure.Petition
  groundActiveAtWillExecution : Evidence := .unknown
  sufficiencyOfApplicableDeadlinesAndProcedure : Evidence := .unknown
  stillSatisfiesApplicationRequirementAtDeath : Evidence := .unknown
  afterExecutionSatisfiesCorrespondingPrerequisites : Evidence := .unknown
  filedBeforeDeathWithinSameTick : Evidence := .unknown
  filedByExecutionWithinSameTick : Evidence := .unknown

/-- Der Antrag nach Satz 2 ist ein eigener Vorgang mit Zeit und konkreter Ehe. -/
def MarriagePetition.filedFor (p : MarriagePetition) (w : FamilyWill) (d : DeathOfSpouse) : Guard :=
  let r := p.rightReview
  let s := p.petition
  if r.marriage.key != w.marriage || s.marriage != w.marriage then
    gap marriageSource "Verfahren und tatsächlicher Antrag betreffen gerade diese Ehe"
  else .all [
    (match s.role with
     | .spouse .. => .check "Der konkret beurkundete Antrag stammt vom verfügenden Ehegatten" (s.applicant == w.maker)
     | .legalRepresentative spouse .. => .check "Der konkret beurkundete Antrag betrifft den rechtlich vertretenen verfügenden Ehegatten"
         (spouse == w.maker)
     | .unknown => gap marriageSource "Wer den Antrag für den verfügenden Ehegatten gestellt hat, ist dargelegt"
     | .disputed => fact marriageSource "Die Zuordnung des gerichtlichen Antrags ist streitig" .disputed
     | _ => .bottom),
    s.standing r,
    if r.groundInitiallyMet == .no && p.groundActiveAtWillExecution == .yes then
      fact marriageSource "Der angeblich bei Errichtung bestehende Aufhebungsgrund wird in seiner Ursprungsakte ausdrücklich verneint" .disputed
    else fact marriageSource "Der konkrete gesetzliche Grund lag bereits bei der Eheschließung vor" r.groundInitiallyMet,
    fact marriageSource "Der konkrete Antrag genügt den zusätzlich einschlägigen Frist- und Verfahrensanforderungen" p.sufficiencyOfApplicableDeadlinesAndProcedure,
    fact marriageSource "Der rechtlich zuständige Antrag erfüllt bei Auflösung durch Tod noch die konkrete Voraussetzung des Satzes 2"
      p.stillSatisfiesApplicationRequirementAtDeath,
    (match s.filed.tick?, d.died.time with
     | some filed,some died =>
       if filed == died then fact marriageSource "Der Antrag ging innerhalb der Todeszeitmarke rechtlich vor dem Tod ein" p.filedBeforeDeathWithinSameTick
       else .check "Die rechtlich maßgebliche Antragstellung liegt vor dem Tod" (filed < died)
     | _,_ => gap marriageSource "Antragstellung und Beendigung der Ehe durch Tod sind zeitlich zugeordnet")]

def MarriagePetition.preparedFor (p : MarriagePetition) (w : FamilyWill) (d : DeathOfSpouse) : Guard := .all [
  p.filedFor w d,
  fact marriageSource "Der gesetzliche Aufhebungsgrund sowie die Antragsberechtigung bestanden rechtlich bereits bei Errichtung"
    p.groundActiveAtWillExecution,
  match p.petition.filed.tick? with
  | some filed =>
    if filed < w.execution.atTime then .top
    else
      let clarified := fact marriageSource "Die zeitlich nachfolgende Antragstellung genügt nach für diese Verfügung geklärter entsprechender Anwendung des § 2336 Absatz 2"
        p.afterExecutionSatisfiesCorrespondingPrerequisites
      if filed == w.execution.atTime then .any [
        fact marriageSource "Der Antrag war innerhalb der Errichtungszeitmarke bereits gestellt" p.filedByExecutionWithinSameTick,
        clarified]
      else clarified
  | none => gap marriageSource "Das Verhältnis der zeitlich konkretisierten Antragstellung zur Errichtung ist geprüft"]

inductive ExclusionBasis where
  | spouseDeprivation (file : DeprivationBasis)
  | soleManagement (review : CommunityTerminationPowers.PetitionReview) (role : SoleApplicant)
  | jointManagement (review : CommunityJointTermination.PetitionReview)
  | marriageAnnulment (review : MarriagePetition)
  | unknown | disputed

def ExclusionBasis.source : ExclusionBasis → String
  | .marriageAnnulment _ => marriageSource
  | _ => dispositionSource

def ExclusionBasis.label : ExclusionBasis → String
  | .spouseDeprivation _ => "Berechtigung zur Entziehung des Ehegattenpflichtteils"
  | .soleManagement .. | .jointManagement _ => "Berechtigung zum Antrag auf Aufhebung derselben Gütergemeinschaft"
  | .marriageAnnulment _ => "Recht zur Aufhebung derselben Ehe und tatsächlich gestellter Antrag"
  | _ => "Weitere in Betracht kommende Ausschließungsgründe"

private def ExclusionBasis.sameLegalRoute : ExclusionBasis → ExclusionBasis → Bool
  | .spouseDeprivation _, .spouseDeprivation _
  | .soleManagement _ .administering, .soleManagement _ .administering
  | .soleManagement _ .other, .soleManagement _ .other
  | .jointManagement _, .jointManagement _
  | .marriageAnnulment _, .marriageAnnulment _
  | .unknown, .unknown | .disputed, .disputed => true
  | _, _ => false

private def rightFromThisCommunity (g : CommunityAssetHoldings.Community) (w : FamilyWill)
    (d : DeathOfSpouse) : Guard :=
  if g.marriage == w.marriage && g.agreement.contract.id == w.agreement &&
      g.agreement.begins.time == d.former.agreement.begins.time && g.reviewedAt == w.execution.atTime then .top
  else gap dispositionSource "Die Antragsberechtigung betrifft genau diese Gütergemeinschaft am konkreten Errichtungsstichtag"

def ExclusionBasis.material (r : ExclusionBasis) (w : FamilyWill) (d : DeathOfSpouse) (ground : String) : Guard :=
  match r with
  | .spouseDeprivation file =>
    let m := file.record.claimed.matter
    .all [file.identifiedBeforeExecution w d d.survivor,
      .check "Die Grundangabe des Ausschlusses benennt gerade das dem überlebenden Ehegatten zugeordnete Verhalten"
        (ground == file.record.claimed.ground.conduct.event.name),
      match m.claimant.relation with
      | .survivingSpouse _ => .top
      | .unknown => gap dispositionSource "Der zugeordnete Pflichtteil ist der des anderen Ehegatten"
      | .disputed => fact dispositionSource "Rechtliche Stellung des anderen Ehegatten zum Pflichtteil ist streitig" .disputed
      | _ => .bottom]
  | .soleManagement review role => .all [
    rightFromThisCommunity review.management.community w d,
    .check "Die zugrunde liegende Aufhebungsfrage ist dem verfügenden Ehegatten und dem angegebenen Sachgrund zugeordnet"
      (review.applicant == w.maker && review.docket == ground),
    match role with
    | .administering => review.managerAcquisitionDanger
    | .other => review.nonManagerMayFile]
  | .jointManagement review => .all [
    rightFromThisCommunity review.management.community w d,
    .check "Die zugrunde liegende Aufhebungsfrage betrifft die verfügenden und anderen Ehegatten derselben Akte"
      (review.applicant == w.maker && review.other == d.survivor && review.application == ground),
    review.mayFile]
  | .marriageAnnulment review => .all [
    .check "Der in der Verfügung benannte Grund betrifft gerade dieses konkret zugeordnete Eheaufhebungsverfahren"
      (review.rightReview.id == ground),review.preparedFor w d]
  | .unknown => gap dispositionSource "Die konkrete gesetzliche Grundlage für den beabsichtigten Ausschluss ist geklärt"
  | .disputed => fact dispositionSource "Die konkrete gesetzliche Grundlage des Ausschlusses ist streitig" .disputed

structure Assertion where
  document : String
  clause : String
  ground : String
  asserter : String
  invoked : Occurrence
  assertsExactlyThisExclusionGround : Evidence := .unknown
  provedAsLegallyRequired : Evidence := .unknown
  invokedAfterDeathWithinSameTick : Evidence := .unknown
  deriving Repr

def Assertion.applies (r : Assertion) (w : FamilyWill) (d : DeathOfSpouse) (ground : String) : Guard :=
  if r.document != w.document || r.clause != w.clause || r.ground != ground then
    gap analogousSource "Die konkret geprüfte Geltendmachung betrifft diese letztwillige Klausel und ihren tatsächlich geltend gemachten Sachgrund"
  else .all [
    .check "Die beweisbelastete Person und der konkrete Vorgang der Geltendmachung sind bezeichnet"
      (!r.asserter.isEmpty && !r.invoked.name.isEmpty),
    r.invoked.observed d.assessedAt "Der bezeichnete Beteiligte macht diesen konkreten Grund nach dem Tod geltend" [analogousSource],
    (match d.died.time with
     | some death => if r.invoked.atTime == death then
         fact analogousSource "Die Geltendmachung erfolgte innerhalb derselben Marke nach dem Erbfall" r.invokedAfterDeathWithinSameTick
       else .check "Geltendmachung folgt der konkreten Auflösung der Ehe durch Tod" (death < r.invoked.atTime)
     | none => gap analogousSource "Erbfall und Geltendmachung dieses Grundes sind zeitlich bestimmt"),
    fact analogousSource "Der bezeichnete Beteiligte beruft sich gerade auf diesen Ausschlussgrund" r.assertsExactlyThisExclusionGround]

structure SpecifiedGround where
  basis : ExclusionBasis
  describedIn : String
  describedClause : String
  ground : String
  givenAtExecution : Evidence := .unknown
  adequatelyIdentifiedByTheClause : Evidence := .unknown
  continuesUnderApplicableForgivenessPrinciples : Evidence := .unknown
  proof : Option Assertion := none
  independentlyEstablishedForThisGroundAndClause : Evidence := .unknown

def SpecifiedGround.stated (r : SpecifiedGround) (w : FamilyWill) : Guard :=
  if r.describedIn != w.document || r.describedClause != w.clause || r.ground.isEmpty then
    gap analogousSource "Die Grundangabe ist der konkret bezeichneten letztwilligen Verfügung und derselben Klausel zugeordnet"
  else .all [
    fact analogousSource "Der konkret bezeichnete Grund gehört nach der entsprechenden Regelung bereits zum Zeitpunkt der Errichtung"
      r.givenAtExecution,
    fact analogousSource "Die konkrete Ausschlussklausel gibt den maßgeblichen Grund rechtlich ausreichend an"
      r.adequatelyIdentifiedByTheClause]

def SpecifiedGround.proofBurden (r : SpecifiedGround) (w : FamilyWill) (d : DeathOfSpouse) : Guard :=
  r.proof.elim (gap analogousSource "Ein konkret beweisbelasteter Beteiligter macht den bezeichneten Ausschlussgrund aus dieser Verfügung geltend")
    (·.applies w d r.ground)

def SpecifiedGround.survivesForgiveness (r : SpecifiedGround) : Guard :=
  match r.basis with
  | .spouseDeprivation file => file.unforgiven
  | _ => fact analogousSource "Der konkrete Grund besteht bei gebotener Prüfung der entsprechenden Regeln über Verzeihung rechtlich fort"
      r.continuesUnderApplicableForgivenessPrinciples

def SpecifiedGround.proved (r : SpecifiedGround) (w : FamilyWill) (d : DeathOfSpouse) : Guard :=
  .any [fact analogousSource "Der konkret zugeordnete Grund ist unabhängig von einer streitigen Geltendmachung rechtlich festgestellt"
      r.independentlyEstablishedForThisGroundAndClause,
    r.proof.elim (gap analogousSource "Ein dem konkreten Grund und Beteiligten zugeordneter Nachweis ist geprüft")
      (fun a => .all [a.applies w d r.ground,
        fact analogousSource "Der konkret zugeordnete Ausschlussgrund ist entsprechend § 2336 Absatz 3 durch den Beteiligten bewiesen"
          a.provedAsLegallyRequired])]

def SpecifiedGround.supports (r : SpecifiedGround) (w : FamilyWill) (d : DeathOfSpouse) : Guard := .all [
  r.basis.material w d r.ground,r.stated w,r.survivesForgiveness,r.proved w d]

structure ExclusionDocument where
  will : FamilyWill
  grounds : List SpecifiedGround
  interpretsAsExcludingThisWholeContinuationOnOwnDeath : Evidence := .unknown
  remainsLegallyEffectiveApartFromListedGrounds : Evidence := .unknown
  listContainsAllLegallyAdducedGroundsForThisClause : Evidence := .unknown

def ExclusionDocument.scope (r : ExclusionDocument) (d : DeathOfSpouse) : Guard := .all [
  r.will.formGuard d dispositionSource,
  fact dispositionSource "Die konkret ausgelegte Klausel schließt die Fortsetzung dieser gesamten Gütergemeinschaft mit dem Tod des Verfügenden aus"
    r.interpretsAsExcludingThisWholeContinuationOnOwnDeath,
  fact dispositionSource "Die Klausel ist materiell und zeitlich wirksam geblieben, soweit dies von anderen Voraussetzungen als den bezeichneten Ausschlussgründen abhängt"
    r.remainsLegallyEffectiveApartFromListedGrounds]

def ExclusionDocument.reconciledGround (r : ExclusionDocument) (d : DeathOfSpouse) (candidate : SpecifiedGround) : Guard :=
  let duplicate := r.grounds.filter fun g => g.describedIn == candidate.describedIn &&
    g.describedClause == candidate.describedClause && g.ground == candidate.ground && g.basis.sameLegalRoute candidate.basis
  let proofs := duplicate.map (·.supports r.will d)
  if proofs.any (·.established) && proofs.any (·.established false) then
    fact analogousSource "Für genau denselben geltend gemachten Rechtsgrund und dieselbe Klausel bestehen gegenläufige Belege" .disputed
  else .any proofs

def ExclusionDocument.groundGuard (r : ExclusionDocument) (d : DeathOfSpouse) : Guard :=
  .any ((r.grounds.map (r.reconciledGround d)) ++
    [if r.listContainsAllLegallyAdducedGroundsForThisClause == .yes then .bottom
     else if r.listContainsAllLegallyAdducedGroundsForThisClause == .disputed then
       fact analogousSource "Der Bestand der hierfür konkret geltend gemachten Gründe ist streitig" .disputed
     else gap analogousSource "Die für die konkrete Ausschlussklausel geltend gemachten Gründe sind vollständig geprüft"])

def ExclusionDocument.effective (r : ExclusionDocument) (d : DeathOfSpouse) : Guard := .all [r.scope d,r.groundGuard d]

inductive ExclusionRecord where
  | document (file : ExclusionDocument)
  | noneProvedAfterCompleteReview (legalExclusionOfContinuationRuledOut : Evidence)
  | unknown | disputed

def ExclusionRecord.effective (r : ExclusionRecord) (d : DeathOfSpouse) : Guard :=
  match r with
  | .document file => file.effective d
  | .noneProvedAfterCompleteReview .yes => .bottom
  | .noneProvedAfterCompleteReview .disputed =>
    fact dispositionSource "Die vollständige Prüfung einer möglichen wirksamen letztwilligen Ausschließung ist streitig" .disputed
  | .noneProvedAfterCompleteReview _ =>
    gap dispositionSource "Eine rechtlich wirksame Ausschließung ist nach vollständiger Prüfung für diesen Erbfall ausdrücklich ausgeschlossen"
  | .unknown => gap dispositionSource "Eine möglicherweise wirksame Ausschließung dieser Fortsetzung ist für den Erbfall ermittelt"
  | .disputed => fact dispositionSource "Eine wirksame Ausschließung genau dieser Fortsetzung ist streitig" .disputed

structure ExclusionReview where
  entry : ContinuationReview
  exclusion : ExclusionRecord

def ExclusionReview.effective (r : ExclusionReview) : Guard := r.exclusion.effective r.entry.death

def ExclusionReview.continues (r : ExclusionReview) (effectiveRefusal : Guard) : Guard :=
  r.entry.continued (.any [r.effective,effectiveRefusal])

def ExclusionReview.estateUnder1510 (r : ExclusionReview) : Guard :=
  .all [r.entry.death.mark fallbackSource,r.effective,r.entry.ordinary r.effective]

def ExclusionReview.estatePath (r : ExclusionReview) (effectiveRefusal : Guard) : Guard :=
  r.entry.ordinary (.any [r.effective,effectiveRefusal])

def ExclusionDocument.rules (r : ExclusionDocument) (d : DeathOfSpouse) : List (Branch String) :=
  let w := r.will
  let subject := w.document ++ " / " ++ w.clause
  let act := some w.execution.atTime
  r.grounds.flatMap fun g =>
    [emit "rechtlich-gepruefter-ausschlussgrund-zur-errichtung" (subject ++ " / " ++ g.ground) g.basis.label
       [g.basis.source,analogousSource] (.all [w.executionGuard d g.basis.source,g.basis.material w d g.ground]) act,
     emit "ausschlussgrund-in-dieser-verfuegung-bezeichnet" (subject ++ " / " ++ g.ground)
       "Der bezeichnete gesetzliche Grund bestand bei der Errichtung und wurde in dieser Klausel rechtlich hinreichend angegeben."
       [analogousSource] (.all [w.executionGuard d analogousSource,g.basis.material w d g.ground,g.stated w]) act,
     emit "beweislast-fuer-den-konkret-geltend-gemachten-ausschlussgrund" (subject ++ " / " ++ g.ground)
       (s!"Die Person, die gerade diesen Grund geltend macht, trägt die zugehörige Beweislast ({g.proof.map (·.asserter) |>.getD "Beteiligter offen"}).")
       [analogousSource] (g.proofBurden w d) (g.proof.map (·.invoked.atTime)),
     emit "einzelner-ausschlussgrund-traegt-die-klausel-nach-beweispruefung" (subject ++ " / " ++ g.ground)
       "Der konkret zugeordnete Ausschlussgrund trägt die Klausel nach Prüfung des Nachweises und möglicher Verzeihung."
       [g.basis.source,analogousSource] (.all [r.scope d,r.reconciledGround d g]) d.died.time]

def ExclusionReview.rules (r : ExclusionReview) (effectiveRefusal : Guard) : List (Branch String) :=
  let d := r.entry.death
  let subject := d.former.agreement.contract.id ++ " / " ++ d.estateId
  let details := match r.exclusion with | .document file => file.rules d | _ => []
  details ++
  [emit "konkrete-fortsetzung-letztwillig-ausgeschlossen" subject
    "Die letztwillige Ausschließung dieser Fortsetzung wirkt mit dem Tod dieses Ehegatten."
    [dispositionSource,marriageSource,analogousSource] r.effective d.died.time,
   emit "fortsetzung-nach-ausschluss-und-ablehnung" subject
    "Die ehevertraglich vorgesehene Fortsetzung dieser Gütergemeinschaft trägt auch nach der Prüfung von Ausschließung und Ablehnung."
    [dispositionSource,marriageSource,fallbackSource] (r.continues effectiveRefusal) d.died.time,
   emit "anteil-des-verstorbenen-am-gesamtgut-faellt-nach-ausschluss-in-den-nachlass" subject
    "Der Anteil des verstorbenen Ehegatten an genau diesem Gesamtgut fällt in seinen Nachlass. Für diesen Erbfall gilt im Übrigen das allgemeine Erbrecht."
    [fallbackSource,estateShareSource] r.estateUnder1510 d.died.time]

end GermanLegalLean.BGB.ContinuedCommunityExclusion
