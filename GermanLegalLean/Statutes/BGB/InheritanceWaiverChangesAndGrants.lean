import GermanLegalLean.Statutes.BGB.InheritanceWaiverEffects
import GermanLegalLean.Statutes.BGB.InheritanceContractDispositions

namespace GermanLegalLean.BGB.InheritanceWaiverChangesAndGrants

open CompulsoryShareBasics (fact gap emit)
open CompulsoryShareDeprivation (strictlyBefore)
open PerformanceBreach (Occurrence)
open InheritanceWaiverFormation (Case Key Interest Agreement cancellationSource)
open InheritanceWaiverEffects (Opening DescendantExtension)

abbrev testamentSource := "bgb.2352.1.testamentary-heir-or-legatee-can-waive-the-designated-gift-by-contract"
abbrev contractGrantSource := "bgb.2352.2.third-party-beneficiary-of-inheritance-contract-can-waive-the-designated-gift"
abbrev appliedSource := "bgb.2352.3.sections2347-to-2349-also-apply-to-the-waiver-of-a-designated-gift"

inductive Extent where
  | entireOriginalAgreement
  | distinctPart (part : String) (legallyAgreedToCancelExactlyThisSeverablePart : Evidence)
  | unknown | disputed
  deriving Repr

def Extent.determined : Extent → Guard
  | .entireOriginalAgreement => .top
  | .distinctPart scope e => .all [
      .check "Der in der Aufhebungsabrede abgegrenzte Teil des ursprünglichen Verzichts ist bezeichnet" !scope.isEmpty,
      fact cancellationSource "Die Parteien haben die Aufhebung dieses abtrennbaren Teils eigenständig und rechtlich wirksam bestimmt" e]
  | .unknown => gap cancellationSource "Der von beiden Parteien vereinbarte vollständige oder abgegrenzte Aufhebungsumfang ist ermittelt"
  | .disputed => fact cancellationSource "Umfang der vertraglichen Aufhebung des konkreten Verzichts ist streitig" .disputed

def Extent.full : Extent → Bool
  | .entireOriginalAgreement => true
  | _ => false

def Extent.description : Extent → String
  | .entireOriginalAgreement => "gesamter ursprünglicher Verzicht"
  | .distinctPart part _ => "abgegrenzter Teil " ++ part
  | _ => "noch zu bestimmender Umfang"

structure Cancellation where
  original : InheritanceWaiverFormation.Review
  rescinding : InheritanceWaiverFormation.Review
  citedOriginal : Key
  citedCancellation : Key
  extent : Extent

def Cancellation.bound (c : Cancellation) : Guard :=
  let a := c.original.contract
  let b := c.rescinding.contract
  .all [c.original.ordinaryWaiver a.interest,c.extent.determined,
    .check "Der neue Vertrag benennt den bereits errichteten Verzicht, denselben rechtlichen Gegenstand und dieselben beiden Parteien"
      (c.citedOriginal == a.key && c.citedCancellation == b.key && a.review.id == b.review.id &&
        a.review.estate == b.review.estate && a.review.asOf == b.review.asOf && a.review.testator == b.review.testator &&
        a.party == b.party && a.interest == b.interest && b.kind == .cancel && a.document != b.document),
    strictlyBefore a.concluding b.concluding cancellationSource "Die Aufhebung folgt auf den wirksam zustande gekommenen Verzichtsvertrag",
    match a.review.knownOpening,b.review.knownOpening with
    | some d,some t =>
      if d.established == .yes && t.established == .yes && (d.name != t.name || d.atTime != t.atTime) then
        fact cancellationSource "Zwei positive Angaben zum Tod derselben Person widersprechen sich" .disputed
      else if d.established == .yes then strictlyBefore b.concluding d cancellationSource
        "Die Aufhebung des Verzichts wurde vor dem bereits belegten Erbfall vereinbart"
      else .top
    | some d,none =>
      if d.established == .yes then strictlyBefore b.concluding d cancellationSource
        "Die Aufhebung des Verzichts wurde wirksam vor dem konkret dokumentierten Erbfall vereinbart"
      else .top
    | _,_ => .top]

def Cancellation.effective (c : Cancellation) : Guard := .all [c.bound,c.rescinding.satisfiesFormAndPartyRequirements]

def Cancellation.forOpening (c : Cancellation) (r : InheritanceWaiverEffects.Review) : Guard :=
  .all [c.effective,r.opening.bound r.agreement,
    .check "Die Aufhebungsfolge betrifft genau den Erbverzicht aus dieser identifizierten Erbfallprüfung"
      (c.original.contract.key == r.agreement.contract.key),
    strictlyBefore c.rescinding.contract.concluding r.opening.event cancellationSource
      "Die Aufhebung liegt vor dem konkret zugeordneten Erbfall"]

def Cancellation.updateOpening (c : Cancellation) (r : InheritanceWaiverEffects.Review) : Option Opening :=
  if (c.forOpening r).established then
    let prior := r.opening.materiallyContinuedToTheOpening
    let updated := if prior == .yes || prior == .disputed then Evidence.disputed
      else if c.extent.full then .no else prior
    some {r.opening with materiallyContinuedToTheOpening := updated}
  else none

def Cancellation.findings (c : Cancellation) : List (Branch String) :=
  let a := c.original.contract
  let b := c.rescinding.contract
  let subject := a.document ++ " · " ++ b.document ++ " · " ++ a.interest.label ++ " · " ++ c.extent.description
  [emit "2351-the-new-contract-cancels-the-original-waiver-in-the-determined-scope" subject
    "Die wirksam formgebundene Aufhebungsabrede erfasst den genau bezeichneten Erbverzicht im ermittelten Umfang. Auf der Erblasserseite sind die nach § 2351 einschlägigen persönlichen Voraussetzungen geprüft."
    cancellationSource c.effective (some b.concluding.atTime)]

structure TestamentaryBenefit where
  will : TestamentaryDesignations.Will
  executed : Occurrence
  clause : String
  person : String
  kind : JointTestamentInterdependence.Kind
  presentlyNamedByThisTestament : Evidence := .unknown
  deriving Repr

def TestamentaryBenefit.qualifies (t : TestamentaryBenefit) (w : Agreement) : Guard := .all [
  t.will.guard [testamentSource],
  .check "Die konkrete bereits errichtete Zuwendung ist dem bezeichneten Erblasser, der verzichtenden Person und genau diesem Vertrag zugeordnet"
    (t.will.review.caseId == w.review.id && t.will.review.asOf == w.review.asOf && t.will.testator == w.review.testator &&
      t.person == w.party && !t.clause.isEmpty && !t.executed.name.isEmpty &&
      t.will.executed.time == some t.executed.atTime),
  t.executed.observed w.review.asOf "Errichtung des für den Zuwendungsverzicht geprüften Testaments" [testamentSource],
  strictlyBefore t.executed w.concluding testamentSource "Die testamentarische Einsetzung oder das Vermächtnis ist vor dieser Vereinbarung getroffen",
  (match t.kind with
   | .heirAppointment => .check "Verzichtsvertrag erfasst die genau bezeichnete testamentarische Erbeinsetzung"
       (w.interest == .heirByWill t.will.id t.clause)
   | .legacy => .check "Verzichtsvertrag erfasst das genau bezeichnete testamentarische Vermächtnis"
       (w.interest == .legateeByWill t.will.id t.clause)
   | .unknown => gap testamentSource "Zuwendungsart dieser testamentarischen Verfügung ist ermittelt"
   | .disputed => fact testamentSource "Rechtliche Einordnung der testamentarischen Zuwendung ist streitig" .disputed
   | _ => .bottom),
  fact testamentSource "Die konkrete Klausel benennt genau diese Person wirksam in der geprüften Stellung als Erbe oder Vermächtnisnehmer"
    t.presentlyNamedByThisTestament]

structure ContractualBenefit where
  contract : InheritanceContractDispositions.ReviewedContract
  clause : InheritanceContractDispositions.Disposition
  beneficiary : String
  alreadyGrantedThisBenefitToThatThirdParty : Evidence := .unknown
  deriving Repr

def ContractualBenefit.qualifies (t : ContractualBenefit) (w : Agreement) : Guard :=
  let a := t.contract.document
  .all [t.clause.appearsIn t.contract contractGrantSource,
    (t.contract.party t.clause.author).personalTestator,
    .check "Zuwendung und Verzicht sind genau demselben Erblasser, dieser Vertragsurkunde und dem individuellen Ausschnitt zugeordnet"
      (a.caseId == w.review.id && a.asOf == w.review.asOf && t.clause.declarant == w.review.testator &&
        w.interest == .benefitForThirdPartyOfInheritanceContract a.id t.clause.clause && t.beneficiary == w.party &&
        t.beneficiary != a.first.person && t.beneficiary != a.second.person),
    strictlyBefore a.concluded w.concluding contractGrantSource
      "Die konkret zugewendete erbvertragliche Position wurde vor dem Zuwendungsverzicht bereits vereinbart",
    (match t.clause.kind with
     | .heirAppointment | .legacy => .top
     | .charge => gap contractGrantSource "Für die in diesem Fall fragliche Auflage ist eine gegebenenfalls nach § 2352 erhebliche eigene Zuwendung gesondert zu prüfen"
     | .choiceOfSuccessionLaw | .other => .bottom
     | .unknown => gap contractGrantSource "Rechtlich bestimmte Zuwendungsart an den konkreten Dritten ist ermittelt"
     | .disputed => fact contractGrantSource "Rechtliche Art dieser zugewandten Drittposition ist streitig" .disputed),
    fact contractGrantSource "Die rechtlich geprüfte Klausel enthält gerade die Zuwendung an diese vom Erbvertragspartner getrennte dritte Person"
      t.alreadyGrantedThisBenefitToThatThirdParty]

inductive Benefit where
  | testamentary (t : TestamentaryBenefit)
  | contractual (a : ContractualBenefit)
  | unknown | disputed
  deriving Repr

structure GiftWaiver where
  waiver : InheritanceWaiverFormation.Review
  original : Benefit

def GiftWaiver.testamentary (r : GiftWaiver) : Guard := match r.original with
  | .testamentary original => original.qualifies r.waiver.contract
  | .contractual _ => .bottom
  | .unknown => gap testamentSource "Die testamentarische Grundlage der konkret geprüften Zuwendung ist zugeordnet"
  | .disputed => fact testamentSource "Die Errichtungsgrundlage der konkreten Zuwendung ist streitig" .disputed

def GiftWaiver.contractual (r : GiftWaiver) : Guard := match r.original with
  | .contractual original => original.qualifies r.waiver.contract
  | .testamentary _ => .bottom
  | .unknown => gap contractGrantSource "Die konkrete erbvertragliche Drittzuwendung ist nachweislich zugeordnet"
  | .disputed => fact contractGrantSource "Erbvertragliche Grundlage der konkreten Zuwendung ist streitig" .disputed

def GiftWaiver.common (r : GiftWaiver) : Guard := .all [
  .check "Die eigenständig geschlossene Abrede betrifft einen neuen Zuwendungsverzicht im bezeichneten Umfang"
    (r.waiver.contract.kind == .conclude),r.waiver.satisfiesFormAndPartyRequirements]

def GiftWaiver.effective (r : GiftWaiver) : Guard := .all [r.common,.any [r.testamentary,r.contractual]]

inductive SuccessorBasis where
  | derivativeFromWaivingParty (legallyOnlyVestsInThisScopeThroughThatPersonsDisqualification : Evidence)
  | independentDisposition | unknown | disputed
  deriving Repr

def SuccessorBasis.bound : SuccessorBasis → Guard
  | .derivativeFromWaivingParty e => fact appliedSource
      "Die zu prüfende Erwerbsposition leitet sich in diesem Ausschnitt nach der getrennt belegten Auslegung vom Ausfall der ursprünglich bedachten Person ab" e
  | .independentDisposition => .bottom
  | .unknown => gap appliedSource "Eigenständige Einsetzung oder vom Ausfall des Bedachten abhängige Erwerbsposition ist für genau diese Person geklärt"
  | .disputed => fact appliedSource "Rechtliche Grundlage der möglichen nachrückenden Zuwendung ist streitig" .disputed

structure Successor where
  opening : Opening
  descendant : DescendantExtension
  sourceInterest : Interest
  position : String
  basis : SuccessorBasis
  deriving Repr

def Successor.extends (s : Successor) (w : GiftWaiver) : Guard := .all [w.effective,
  s.opening.stillApplies w.waiver,s.descendant.bound w.waiver s.opening,
  .check "Die geprüfte nachrückende Erwerbsposition betrifft genau den bezeichneten Zuwendungsausschnitt"
    (s.sourceInterest == w.waiver.contract.interest && !s.position.isEmpty &&
      s.position == s.descendant.claimedScope),
  s.basis.bound,s.descendant.terms.defaultRule]

def GiftWaiver.findings (r : GiftWaiver) (s : Option Successor := none) : List (Branch String) :=
  let c := r.waiver.contract
  let subject := c.document ++ " · " ++ c.party ++ " · " ++ c.interest.label
  let time := some c.concluding.atTime
  [emit "2352-exact-testamentary-appointment-or-legacy-waived" subject
    "Der Vertrag mit dem Erblasser erfasst die genau bezeichnete testamentarische Erbeinsetzung oder das Vermächtnis der bedachten Person."
    testamentSource (.all [r.common,r.testamentary]) time,
   emit "2352-exact-inheritance-contract-benefit-for-a-third-party-waived" subject
    "Der Vertrag mit dem Erblasser erfasst die konkret zugeordnete Zuwendung an einen Dritten aus dem bezeichneten Erbvertrag."
    contractGrantSource (.all [r.common,r.contractual]) time,
   emit "2352-personal-and-form-requirements-apply-to-this-gift-waiver" subject
    "Auf die konkret geprüfte Verzichtsvereinbarung über diese Zuwendung werden die persönlichen Voraussetzungen und die Formvorschriften der §§ 2347 und 2348 angewendet."
    appliedSource r.effective time,
   emit "2352-corresponding-extension-to-this-successor-position" (subject ++ s.elim ""
      (fun e => " · " ++ e.descendant.descendant ++ " · " ++ e.position))
    "Unter der entsprechend angewendeten Regel des § 2349 erfasst der konkrete Zuwendungsverzicht auch diese in derselben Zuwendung abgeleitete Position."
    appliedSource (s.elim (gap appliedSource "Konkrete Nachrückerposition und gegebenenfalls abweichende Bestimmung sind ermittelt") (·.extends r))
    (s.map (·.opening.event.atTime))]

namespace Examples

open InheritanceWaiverFormation.Examples (agreement initial individual makeReview overview party)
open InheritanceWaiverEffects.Examples (effectOf extension death)

private def whole : Cancellation :=
  let cancellation := makeReview (agreement "Aufhebungsurkunde A41" .statutoryInheritance .cancel 57 283)
  ⟨initial,cancellation,initial.contract.key,cancellation.contract.key,.entireOriginalAgreement⟩

private def partOnly : Cancellation := {whole with extent := .distinctPart "Ausgewiesener Ausschnitt L22" .yes}
private def alienOriginal : Cancellation := {whole with citedOriginal.contractId := "Andere Vereinbarung V33"}
private def noNotary : Cancellation := {whole with rescinding.form := .documentaryWithoutNotarialAct}
private def sameOccurrence : Cancellation :=
  let before := whole.rescinding.contract
  let afterward := {before with concluding.name := initial.contract.concluding.name}
  let rebound := {afterward with testator.declaration.contract := afterward.key,counterparty.contract := afterward.key}
  let review := makeReview rebound
  {whole with rescinding := review,citedCancellation := rebound.key}
private def disputedHistory : InheritanceWaiverEffects.Review := effectOf initial
private def noContinuationListed : InheritanceWaiverEffects.Review := {disputedHistory with opening.materiallyContinuedToTheOpening := .unknown}

private def originalEvaluation : TestamentaryDesignations.Evaluation :=
  ⟨overview.id,"Getrennt belegte letztwillige Zuwendung",overview.asOf,.yes⟩
private def will : TestamentaryDesignations.Will := ⟨originalEvaluation,"Testament OW6",overview.testator,
  InheritanceAcceptance.Observed.at 54⟩
private def originalAct : Occurrence := ⟨"Errichtung des Testaments W54",54,.yes⟩
private def testamentary (kind : JointTestamentInterdependence.Kind) (interest : Interest) : GiftWaiver :=
  let selected := agreement "Zuwendungsverzicht WV4" interest
  let original : TestamentaryBenefit := ⟨will,originalAct,"Klausel K19",party,kind,.yes⟩
  ⟨makeReview selected,.testamentary original⟩

private def appointed : GiftWaiver := testamentary .heirAppointment (.heirByWill will.id "Klausel K19")
private def legacy : GiftWaiver := testamentary .legacy (.legateeByWill will.id "Klausel K19")
private def wrongClause : GiftWaiver := testamentary .legacy (.legateeByWill will.id "Klausel A81")
private def noForm : GiftWaiver := {legacy with waiver.form := .documentaryWithoutNotarialAct}

private def contractSide (who : String) : InheritanceContractFormation.Party :=
  ⟨who,.testator,.personally who .yes,.yes,individual who 72 43,.yes,none⟩
private def inheritanceAgreement (other : String) : InheritanceContractFormation.Contract :=
  ⟨"Erbvertrag ER3",overview.id,contractSide overview.testator,contractSide other,
    ⟨"Errichtung der erbvertraglichen Urkunde R72",72,.yes⟩,overview.asOf,.yes,.yes⟩
private def thirdParty (other : String) : GiftWaiver :=
  let contract := inheritanceAgreement other
  let disposition : InheritanceContractDispositions.Disposition :=
    ⟨contract.id,"Vermächtnis an Karin",.first,overview.testator,.legacy,.contractual .yes,.yes⟩
  let original : ContractualBenefit := ⟨.legallyAssessed contract .yes,disposition,party,.yes⟩
  ⟨makeReview (agreement "Zuwendungsverzicht D82" (.benefitForThirdPartyOfInheritanceContract contract.id disposition.clause)),
    .contractual original⟩
private def fromThirdParty : GiftWaiver := thirdParty "Andere Erbvertragspartei Greta"
private def originalContractingParty : GiftWaiver := thirdParty party

private def grandson (r : GiftWaiver) : Successor :=
  let effects := effectOf r.waiver
  let d := extension effects
  ⟨effects.opening,d,r.waiver.contract.interest,d.claimedScope,.derivativeFromWaivingParty .yes⟩
private def independentlyAppointed : Successor := {grandson appointed with basis := .independentDisposition}
private def noExtension : Successor := {grandson appointed with descendant.terms := .expresslyExcludes}

set_option maxHeartbeats 70000000
set_option maxRecDepth 18000

theorem cancellation_requires_the_precise_original_and_the_prescribed_form :
    whole.effective.established && alienOriginal.effective.established false &&
    noNotary.effective.established false && sameOccurrence.effective.gaps.any (·.evidence == .disputed) := by decide +kernel

theorem the_opening_adapter_preserves_a_partial_scope_and_reports_contrary_history :
    (whole.updateOpening noContinuationListed).any (·.materiallyContinuedToTheOpening == .no) &&
    (partOnly.updateOpening noContinuationListed).any (·.materiallyContinuedToTheOpening == .unknown) &&
    (whole.updateOpening disputedHistory).any (·.materiallyContinuedToTheOpening == .disputed) := by decide +kernel

theorem the_testamentary_and_contractual_waiver_routes_require_the_actual_grant_and_beneficiary :
    appointed.effective.established && legacy.effective.established && wrongClause.effective.established false &&
    fromThirdParty.effective.established && originalContractingParty.effective.established false := by decide +kernel

theorem section2352_extension_depends_on_the_particular_successor_position :
    ((grandson appointed).extends appointed).established &&
    (independentlyAppointed.extends appointed).established false && (noExtension.extends appointed).established false := by decide +kernel

private def cancellationCase (id description : String) (r : Cancellation) : PackageCase :=
  let old := noContinuationListed
  let effect := (r.updateOpening old).map (fun o => {old with opening := o})
  ⟨"IWCG-" ++ id,description,r.findings ++ effect.elim [] (·.findings),some overview.asOf,[],
   ["Form, persönliche Wirksamkeitsvoraussetzungen und Umfang werden am Aufhebungsvertrag geprüft. Einen erneuten Erbgang berechnet diese Prüfung nur mit eigener Folgeakte."]⟩

private def benefitCase (id description : String) (r : GiftWaiver) (s : Option Successor := none) : PackageCase :=
  ⟨"IWCG-" ++ id,description,r.findings s,some overview.asOf,[],
   ["Die zugrunde liegende Verfügung, das mögliche Nachrücken und der Verzichtsvertrag sind eigenständige Rechtsgegenstände. Andere Einsetzungen werden getrennt beurteilt."]⟩

def cases : List PackageCase := [
  cancellationCase "CANCEL-EXACT-EXISTING-WAIVER" "Beide ursprünglichen Parteien heben den bezeichneten Erbverzicht wirksam durch einen neuen beurkundeten Vertrag vor dem Erbfall auf." whole,
  cancellationCase "CANCEL-ONE-SEVERABLE-SCOPE" "Die Parteien heben einen eigenständig beurteilten Teil des bestehenden Verzichts auf. Der frühere Vertrag wird außerhalb des bezeichneten Teils gesondert geprüft." partOnly,
  cancellationCase "CANCELLATION-REFERS-TO-DIFFERENT-ORIGINAL" "Die Aufhebungsurkunde bezeichnet einen anderen Erbverzicht." alienOriginal,
  cancellationCase "CANCELLATION-LACKS-NOTARIAL-FORM" "Die Parteien wollen die bestehende Vereinbarung aufheben. Sie haben nur einen privatschriftlichen Text." noNotary,
  cancellationCase "CANCELLATION-REUSES-ORIGINAL-EVENT-ID" "Verzicht und spätere Aufhebung sind unter derselben Ereigniskennung mit verschiedenen bestätigten Zeitpunkten dokumentiert." sameOccurrence,
  benefitCase "WAIVER-OF-A-TESTAMENTARY-APPOINTMENT" "Die im Testament eingesetzte Person verzichtet in einer eigenen beurkundeten Vereinbarung mit dem Erblasser auf genau diese Zuwendung." appointed (some (grandson appointed)),
  benefitCase "WAIVER-OF-A-TESTAMENTARY-LEGACY" "Die konkret bezeichnete Vermächtnisnehmerin verzichtet auf ihr Vermächtnis." legacy,
  benefitCase "WRONG-TESTAMENTARY-CLAUSE" "Der Verzicht nennt eine andere Klausel desselben Testaments." wrongClause,
  benefitCase "WAIVER-OF-A-TESTAMENTARY-LEGACY-HAS-NO-FORM" "Die Vermächtnisnehmerin hat den Verzicht nur privatschriftlich vereinbart." noForm,
  benefitCase "AGREEMENT-GIFTS-TO-AN-IDENTIFIED-THIRD-PARTY" "Der ursprüngliche Erbvertrag enthält ein Vermächtnis an eine außenstehende Dritte. Die Bedachte verzichtet beim Erblasser auf dieses Vermächtnis." fromThirdParty,
  benefitCase "ORIGINAL-CONTRACTING-PARTY-IS-NO-THIRD-PARTY" "Die im ursprünglichen Erbvertrag bedachte Person hat den Erbvertrag selbst als Vertragspartei abgeschlossen." originalContractingParty,
  benefitCase "SEPARATELY-APPOINTED-SUCCESSOR-REMAINS-OUTSIDE" "Für die nachfolgende Person ist eine Eigenberufung getrennt festgestellt." appointed (some independentlyAppointed),
  benefitCase "CONTRARY-TERM-OF-GIFT-WAIVER" "Der Verzicht erfasst nach der rechtlich geprüften Vereinbarung die bezeichnete nachrückende Person ausdrücklich nicht." appointed (some noExtension)]

end Examples

def package : Package := ⟨"inheritance-waiver-changes-and-grants","Erbverzicht aufheben und auf testamentarische oder erbvertragliche Zuwendungen verzichten",Examples.cases⟩

end GermanLegalLean.BGB.InheritanceWaiverChangesAndGrants
