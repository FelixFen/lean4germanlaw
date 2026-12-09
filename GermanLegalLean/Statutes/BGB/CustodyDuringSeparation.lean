import GermanLegalLean.Statutes.BGB.ParentalCustody

namespace GermanLegalLean.BGB.CustodyDuringSeparation

open KinshipAndParentage (Event Capacity capacityIs)

private def jointApplicationId := "bgb.1671.1.1.joint-custody-application"
private def jointDispositionId := "bgb.1671.1.2.joint-custody-ruling"
private def jointConsentId := "bgb.1671.1.2.1.other-parent-consent-and-opposition"
private def jointBestWelfareId := "bgb.1671.1.2.2.transfer-best-for-child"
private def fatherApplicationId := "bgb.1671.2.1.father-application-after-maternal-custody"
private def maternalDispositionId := "bgb.1671.2.2.maternal-custody-ruling"
private def maternalConsentId := "bgb.1671.2.2.1.maternal-consent-and-exceptions"
private def paternalBestWelfareId := "bgb.1671.2.2.2.joint-unavailable-and-best-for-child"
private def adoptionSuspensionId := "bgb.1671.3.1.adoption-suspension-application-fiction"
private def adoptionDispositionId := "bgb.1671.3.2.adoption-suspension-ruling"
private def otherRulesId := "bgb.1671.4.1.other-statutory-arrangement"
private def incapablePauseId := "bgb.1673.1.1.incapacity-suspension"
private def limitedPauseId := "bgb.1673.2.1.limited-capacity-suspension"
private def limitedPersonalCareId := "bgb.1673.2.2.concurrent-personal-care"
private def limitedNoRepresentationId := "bgb.1673.2.2.no-child-representation"
private def minorOpinionId := "bgb.1673.2.3.minor-parent-opinion-priority"
private def disputeReferenceId := "bgb.1673.2.3.consensus-and-court-reference"
private def factualPauseId := "bgb.1674.1.1.judicial-factual-suspension"
private def factualRevivalId := "bgb.1674.2.1.judicial-factual-revival"
private def confidentialPauseId := "bgb.1674a.1.confidential-birth-suspension"
private def confidentialRevivalId := "bgb.1674a.2.confidential-birth-revival"
private def cannotExerciseWhilePausedId := "bgb.1675.1.no-exercise-while-suspended"
private def deathTimeEndsCustodyId := "bgb.1677.1.assumed-death-ends-custody"
private def otherParentExerciseId := "bgb.1678.1.1.other-parent-exercises-alone"
private def soleCustodyExceptionId := "bgb.1678.1.1.privileged-sole-custody-exception"
private def suspensionTransferId := "bgb.1678.2.1.court-transfer-during-indefinite-suspension"
private def jointDeathSuccessionId := "bgb.1680.1.1.joint-custody-survivor"
private def soleDeathTransferId := "bgb.1680.2.1.court-transfer-to-survivor"
private def withdrawalCorrespondenceId := "bgb.1680.3.1.corresponding-on-withdrawal"
private def declaredDeathCorrespondenceId := "bgb.1681.1.1.corresponding-on-declared-death"
private def transferBackToLivingParentId := "bgb.1681.2.1.transfer-back-on-application"
private def spouseStayOrderId := "bgb.1682.1.spouse-stay-order"
private def otherStayOrderId := "bgb.1682.2.partner-or-other-contact-person"

private def fact (source label : String) (evidence : Evidence) : Guard := .fact label evidence [source]
private def absent (source label : String) (evidence : Evidence) : Guard := .deny (fact source label evidence)
private def noEvent : Event := { occurred := .no }

inductive ParentRole where
  | mother | father | otherLegalParent | noLegalParent | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive CustodyBasis where
  | joint | motherSole1626aThree | soleTransfer1671 | otherSole | none | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive Scope where
  | entire | personal | property | residenceDetermination | specified (name : String)
  deriving BEq, DecidableEq, Repr

def Scope.description : Scope → String
  | .entire => "gesamte elterliche Sorge"
  | .personal => "Personensorge"
  | .property => "Vermögenssorge"
  | .residenceDetermination => "Aufenthaltsbestimmungsrecht"
  | .specified name => name

structure ScopeEvent where
  occurred : Event := {}
  coversConsideredScope : Evidence := .unknown
  deriving Repr

def ScopeEvent.byCutoff (e : ScopeEvent) (source label : String) (t : Tick) : Guard :=
  .all [e.occurred.byCutoff source label t, fact source "Ereignis umfasst den genau bezeichneten Sorgerechtsbereich"
    e.coversConsideredScope]

private def parentIs (actual expected : ParentRole) (source label : String) : Guard :=
  fact source label (match actual with
    | .unknown => .unknown | .disputed => .disputed | _ => if actual == expected then .yes else .no)

private def custodyBasisIs (actual : CustodyBasis) (pred : CustodyBasis → Bool) (source label : String) : Guard :=
  fact source label (match actual with
    | .unknown => .unknown | .disputed => .disputed | state => if pred state then .yes else .no)

def jointCustodyBasis (actual : CustodyBasis) (source : String) : Guard :=
  custodyBasisIs actual (· == .joint) source "Ausgangssorge im betreffenden Bereich steht beiden Eltern gemeinsam zu"

def specifiedSoleCareBasis (actual : CustodyBasis) (source : String) : Guard :=
  custodyBasisIs actual (fun basis => basis == .motherSole1626aThree || basis == .soleTransfer1671) source
    "Alleinsorge für den bezeichneten Bereich folgt aus § 1626a Absatz 3 oder § 1671"

private def precedes (source label : String) (first next : Event) : Guard :=
  .all [fact source (label ++ " · früheres Ereignis") first.occurred,
    fact source (label ++ " · späteres Ereignis") next.occurred,
    match first.time, next.time with
    | some a, some b => if a == b then fact source (label ++ " · Reihenfolge innerhalb derselben Zeitmarke offen") .unknown
        else .check label (a < b)
    | _, _ => fact source (label ++ " · Reihenfolge") .unknown]

structure SeparationFacts where
  scope : Scope := .entire
  twoLegalParentsAndSameChild : Evidence := .unknown
  parentApplying : ParentRole := .unknown
  liveApartNotMerelyTemporary : Evidence := .unknown
  basis : CustodyBasis := .unknown
  otherParentConsented : Event := {}
  childAtLeastFourteenAtReferenceTime : Evidence := .unknown
  childOpposedTransfer : Event := {}
  endingJointAndGrantingTransferBest : Evidence := .unknown
  transferContraryToChildWelfare : Evidence := .unknown
  jointCustodyAvailable : Evidence := .unknown
  grantingFatherCustodyBest : Evidence := .unknown
  filedSoleCustodyApplication : ScopeEvent := {}
  mothersCustodySuspendedBy1751 : ScopeEvent := {}
  filedPaternalJointApplication1626aTwo : ScopeEvent := {}
  otherStatutoryArrangementRequired : Evidence := .unknown
  soleCustodyTransferOrder : ScopeEvent := {}
  deriving Repr

def parentsSeparated (f : SeparationFacts) (source : String) : Guard :=
  .all [fact source "Beide Personen sind rechtlich Eltern desselben Kindes" f.twoLegalParentsAndSameChild,
    fact source "Eltern leben nicht nur vorübergehend getrennt" f.liveApartNotMerelyTemporary]

def jointApplicationPossible (f : SeparationFacts) : Guard :=
  .all [parentsSeparated f jointApplicationId, jointCustodyBasis f.basis jointApplicationId,
    .deny (parentIs f.parentApplying .noLegalParent jointApplicationId "Antragsteller ist nicht Elternteil")]

def paternalApplicationPossible (f : SeparationFacts) : Guard :=
  .all [parentsSeparated f fatherApplicationId,
    parentIs f.parentApplying .father fatherApplicationId "Gerade der rechtliche Vater stellt den Antrag",
    custodyBasisIs f.basis (· == .motherSole1626aThree) fatherApplicationId "Alleinsorge der Mutter nach § 1626a Absatz 3"]

def effectiveChildOpposition (f : SeparationFacts) (source : String) (t : Tick) : Guard :=
  .all [fact source "Das Kind hat sein 14. Lebensjahr im maßgeblichen Zeitpunkt vollendet"
      f.childAtLeastFourteenAtReferenceTime,
    f.childOpposedTransfer.byCutoff source "Kind hat dem genau bezeichneten Sorgerechtswechsel wirksam widersprochen" t]

def consentPathJoint (f : SeparationFacts) (t : Tick) : Guard :=
  .all [f.otherParentConsented.byCutoff jointConsentId "Der andere Elternteil hat dem konkret beantragten Umfang zugestimmt" t,
    .deny (effectiveChildOpposition f jointConsentId t)]

def bestWelfarePathJoint (f : SeparationFacts) : Guard :=
  fact jointBestWelfareId "Aufhebung der gemeinsamen Sorge und Übertragung auf den Antragsteller entsprechen voraussichtlich dem Kindeswohl am besten"
    f.endingJointAndGrantingTransferBest

def consentPathMaternal (f : SeparationFacts) (t : Tick) : Guard :=
  .all [f.otherParentConsented.byCutoff maternalConsentId "Die Mutter hat dem konkret beantragten Umfang zugestimmt" t,
    absent maternalConsentId "Die Übertragung widerspricht dem Kindeswohl" f.transferContraryToChildWelfare,
    .deny (effectiveChildOpposition f maternalConsentId t)]

def bestWelfarePathMaternal (f : SeparationFacts) : Guard :=
  .all [absent paternalBestWelfareId "Gemeinsame elterliche Sorge kommt rechtlich in Betracht" f.jointCustodyAvailable,
    fact paternalBestWelfareId "Übertragung der Sorge auf den Vater entspricht voraussichtlich dem Kindeswohl am besten"
      f.grantingFatherCustodyBest]

def otherStatutoryArrangementBlocks (f : SeparationFacts) : Guard :=
  fact otherRulesId "Andere Vorschrift regelt die Sorge für den beantragten Bereich zwingend abweichend"
    f.otherStatutoryArrangementRequired

def jointApplicationMustBeGranted (f : SeparationFacts) (t : Tick) : Guard :=
  .all [jointApplicationPossible f,
    f.filedSoleCustodyApplication.byCutoff jointDispositionId "Antrag auf konkrete Alleinsorge ist wirksam gestellt" t,
    .any [consentPathJoint f t, bestWelfarePathJoint f], .deny (otherStatutoryArrangementBlocks f)]

def paternalApplicationMustBeGranted (f : SeparationFacts) (t : Tick) : Guard :=
  .all [paternalApplicationPossible f,
    f.filedSoleCustodyApplication.byCutoff maternalDispositionId "Vater beantragt seine Alleinsorge im fraglichen Umfang" t,
    .any [consentPathMaternal f t, bestWelfarePathMaternal f], .deny (otherStatutoryArrangementBlocks f)]

def adoptiveConsentApplicationFiction (f : SeparationFacts) (t : Tick) : Guard :=
  .all [fact adoptionSuspensionId "Beide Personen sind rechtlich Eltern desselben Kindes" f.twoLegalParentsAndSameChild,
    parentIs f.parentApplying .father adoptionSuspensionId "Antrag stammt vom rechtlichen Vater",
    f.mothersCustodySuspendedBy1751.byCutoff adoptionSuspensionId "Sorge der Mutter ruht aufgrund § 1751 Absatz 1 Satz 1" t,
    f.filedPaternalJointApplication1626aTwo.byCutoff adoptionSuspensionId "Vater hat gemeinsame Sorge nach § 1626a Absatz 2 beantragt" t]

def fictionalPaternalApplicationMustBeGranted (f : SeparationFacts) (t : Tick) : Guard :=
  .all [adoptiveConsentApplicationFiction f t,
    absent adoptionDispositionId "Übertragung auf den Vater widerspricht dem Kindeswohl" f.transferContraryToChildWelfare,
    .deny (otherStatutoryArrangementBlocks f)]

def actualSoleCustodyTransfer (f : SeparationFacts) (t : Tick) : Guard :=
  f.soleCustodyTransferOrder.byCutoff jointApplicationId "Wirksamer gerichtlicher Beschluss hat Alleinsorge im bezeichneten Umfang übertragen" t

inductive RepresentativeRole where
  | guardian | custodian | otherParent | otherAuthorized | none | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure SuspensionFacts where
  scope : Scope := .entire
  aroseForLegalCustodian : Evidence := .unknown
  parentCapacityNow : Capacity := .unknown
  parentIsMinorNow : Evidence := .unknown
  statutoryRepresentative : RepresentativeRole := .unknown
  specifiedAreaIsPersonal : Evidence := .unknown
  disputeOnPersonalCare : Evidence := .unknown
  courtMayResolveSpecificDispute : ParentalCustody.DecisionFacts := {}
  actualInabilityToExerciseNow : Evidence := .unknown
  factualSuspensionFinding : ScopeEvent := {}
  factualRevivalFinding : ScopeEvent := {}
  confidentialBirthConfirmed : Event := {}
  courtFoundParentProvidedRequiredData : ScopeEvent := {}
  otherLegallyEffectiveSuspension : ScopeEvent := {}
  effectsOfOtherSuspensionContinue : Evidence := .unknown
  deriving Repr

def legalCustodianContext (f : SuspensionFacts) (source : String) : Guard :=
  fact source "Betroffener Elternteil hat die Ausgangssorge für genau den geprüften Bereich" f.aroseForLegalCustodian

def incapacitySuspends (f : SuspensionFacts) : Guard :=
  .all [legalCustodianContext f incapablePauseId,
    capacityIs incapablePauseId "Elternteil ist derzeit geschäftsunfähig" f.parentCapacityNow [.incapable]]

def limitedCapacitySuspends (f : SuspensionFacts) : Guard :=
  .all [legalCustodianContext f limitedPauseId,
    capacityIs limitedPauseId "Elternteil ist derzeit beschränkt geschäftsfähig" f.parentCapacityNow [.limited]]

def actualInability (f : SuspensionFacts) : Guard :=
  .all [legalCustodianContext f factualPauseId,
    fact factualPauseId "Elternteil ist aktuell tatsächlich an der Ausübung dieser Sorge verhindert"
      f.actualInabilityToExerciseNow]

def aroseFactualSuspension (f : SuspensionFacts) (t : Tick) : Guard :=
  .all [legalCustodianContext f factualPauseId,
    f.factualSuspensionFinding.byCutoff factualPauseId
      "Familiengericht hat länger andauernde tatsächliche Nichtausübbarkeit rechtlich wirksam festgestellt" t]

def courtFoundFactualRevival (f : SuspensionFacts) (t : Tick) : Guard :=
  .all [aroseFactualSuspension f t,
    f.factualRevivalFinding.byCutoff factualRevivalId "Familiengericht hat den Wegfall des tatsächlichen Ruhensgrunds festgestellt" t,
    precedes factualRevivalId "Feststellung des Wegfalls folgt der das Ruhen begründenden Feststellung"
      f.factualSuspensionFinding.occurred f.factualRevivalFinding.occurred]

def factualSuspensionNow (f : SuspensionFacts) (t : Tick) : Guard :=
  .all [aroseFactualSuspension f t, .deny (courtFoundFactualRevival f t)]

def aroseConfidentialSuspension (f : SuspensionFacts) (t : Tick) : Guard :=
  .all [legalCustodianContext f confidentialPauseId,
    f.confidentialBirthConfirmed.byCutoff confidentialPauseId
      "Geburt des Kindes ist rechtlich als vertrauliche Geburt nach § 25 Absatz 1 SchKG festgestellt" t]

def courtFoundConfidentialRevival (f : SuspensionFacts) (t : Tick) : Guard :=
  .all [aroseConfidentialSuspension f t,
    f.courtFoundParentProvidedRequiredData.byCutoff confidentialRevivalId
      "Familiengericht hat festgestellt, dass ein Elternteil ihm die erforderlichen Angaben für den Geburtseintrag gemacht hat" t,
    precedes confidentialRevivalId "Gerichtliche Feststellung folgt der vertraulichen Geburt"
      f.confidentialBirthConfirmed f.courtFoundParentProvidedRequiredData.occurred]

def confidentialSuspensionNow (f : SuspensionFacts) (t : Tick) : Guard :=
  .all [aroseConfidentialSuspension f t, .deny (courtFoundConfidentialRevival f t)]

def otherSuspensionNow (f : SuspensionFacts) (t : Tick) : Guard :=
  .all [legalCustodianContext f cannotExerciseWhilePausedId,
    f.otherLegallyEffectiveSuspension.byCutoff cannotExerciseWhilePausedId "Ein weiterer gesetzlicher Ruhensgrund steht fest" t,
    fact cannotExerciseWhilePausedId "Anderer Ruhensgrund wirkt im bezeichneten Umfang fort" f.effectsOfOtherSuspensionContinue]

def suspensionIndependentOfCapacity (f : SuspensionFacts) (t : Tick) : Guard :=
  .any [factualSuspensionNow f t, confidentialSuspensionNow f t, otherSuspensionNow f t]

def parentalCustodySuspended (f : SuspensionFacts) (t : Tick) : Guard :=
  .any [incapacitySuspends f, limitedCapacitySuspends f, suspensionIndependentOfCapacity f t]

private def legalRepresentativeIdentified (f : SuspensionFacts) : Guard :=
  fact limitedPersonalCareId "Gesetzlicher Vertreter des Kindes ist in dieser Frage rechtlich bestimmt"
    (match f.statutoryRepresentative with
      | .none => .no | .unknown => .unknown | .disputed => .disputed | _ => .yes)

private def personalScope (f : SuspensionFacts) : Guard :=
  fact limitedPersonalCareId "Geprüfte Angelegenheit gehört zur Personensorge" (match f.scope with
    | .personal | .residenceDetermination => .yes | .specified _ => f.specifiedAreaIsPersonal | _ => .no)

def limitedParentSharesPersonalCare (f : SuspensionFacts) (t : Tick) : Guard :=
  .all [limitedCapacitySuspends f, personalScope f, legalRepresentativeIdentified f,
    .deny (suspensionIndependentOfCapacity f t)]

def parentLacksRepresentationUnder1673 (f : SuspensionFacts) : Guard := limitedCapacitySuspends f

def retainedPersonalCareWithinScope (f : SuspensionFacts) (t : Tick) : Guard :=
  match f.scope with
  | .entire => limitedParentSharesPersonalCare { f with scope := .personal } t
  | _ => limitedParentSharesPersonalCare f t

def exerciseBarWhileSuspended (f : SuspensionFacts) (t : Tick) : Guard :=
  .all [parentalCustodySuspended f t, .deny (retainedPersonalCareWithinScope f t)]

def exerciseRevivedAfterCourtFinding (f : SuspensionFacts) (t : Tick) : Guard :=
  .all [.any [courtFoundFactualRevival f t, courtFoundConfidentialRevival f t],
    .deny (parentalCustodySuspended f t)]

def suitabilityOfMinorOpinionPriority (f : SuspensionFacts) : Guard :=
  .all [fact minorOpinionId "Beschränkt geschäftsfähiger Elternteil ist minderjährig" f.parentIsMinorNow,
    fact minorOpinionId "Gesetzlicher Vertreter ist Vormund oder Pfleger" (match f.statutoryRepresentative with
      | .guardian | .custodian => .yes | .unknown => .unknown | .disputed => .disputed | _ => .no)]

def minorParentOpinionPrevails (f : SuspensionFacts) (t : Tick) : Guard :=
  .all [limitedParentSharesPersonalCare f t, fact minorOpinionId "Es gibt eine Meinungsverschiedenheit in der Personensorge"
      f.disputeOnPersonalCare, suitabilityOfMinorOpinionPriority f]

def alternativeDisputeRulesApply (f : SuspensionFacts) (t : Tick) : Guard :=
  .all [limitedParentSharesPersonalCare f t, fact disputeReferenceId "Es gibt eine Meinungsverschiedenheit in der Personensorge"
      f.disputeOnPersonalCare, .deny (suitabilityOfMinorOpinionPriority f)]

def alternativeCourtDecisionPossible (f : SuspensionFacts) (t : Tick) : Guard :=
  .all [alternativeDisputeRulesApply f t, ParentalCustody.courtMayAssignDecision f.courtMayResolveSpecificDispute]

inductive DeathFindingKind where
  | formallyDeclared | judiciallyDeterminedDeathTime | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure DeclaredDeathFacts where
  kind : DeathFindingKind := .unknown
  decisionEffective : Event := {}
  consideredPersonAndScopeMatched : Evidence := .unknown
  legalDeathAt : Option Tick := none
  deriving Repr

def deathDecisionEffective (f : DeclaredDeathFacts) (t : Tick) : Guard :=
  .all [fact deathTimeEndsCustodyId "Kind und rechtlich betroffener Elternteil sind dem früheren Sorgebereich zugeordnet"
      f.consideredPersonAndScopeMatched,
    fact deathTimeEndsCustodyId "Todeserklärung oder Feststellung der Todeszeit nach Verschollenheitsgesetz liegt vor"
      (match f.kind with
        | .formallyDeclared | .judiciallyDeterminedDeathTime => .yes
        | .other => .no | .unknown => .unknown | .disputed => .disputed),
    f.decisionEffective.byCutoff deathTimeEndsCustodyId "Gerichtliche Todesentscheidung ist bereits wirksam" t]

def custodyEndedByDeathDecision (f : DeclaredDeathFacts) (t : Tick) : Guard :=
  .all [deathDecisionEffective f t,
    match f.legalDeathAt, f.decisionEffective.time with
    | some death, some decision =>
      if death ≤ decision then .check s!"Gesetzlich maßgeblicher Todeszeitpunkt t={death} liegt am Bezugszeitpunkt zurück" (death ≤ t)
      else fact deathTimeEndsCustodyId "Vorgegebener Todeszeitpunkt liegt nach der wirksamen Feststellung" .disputed
    | _, _ => fact deathTimeEndsCustodyId "Wirksamkeitszeitpunkt der Entscheidung und festgestellter Todeszeitpunkt sind getrennt belegt" .unknown]

structure OtherParentFacts where
  scope : Scope := .entire
  affectedAndOtherLegalParentsIdentified : Evidence := .unknown
  priorSorge : CustodyBasis := .unknown
  preventedParent : SuspensionFacts := {}
  otherParentHasLegalExerciseCapacity : Evidence := .unknown
  noProspectSuspensionWillEnd : Evidence := .unknown
  transferContraryToChildWelfare : Evidence := .unknown
  transferToOtherParentOrder : ScopeEvent := {}
  deriving Repr

def sameMatter (scope other : Scope) (source : String) : Guard :=
  .atom ⟨s!"Beide Befunde betreffen denselben Sorgerechtsbereich · {scope.description}",
      if scope == other then .yes else .no, .comparison, [source]⟩

def preventedOrSuspendedParent (f : OtherParentFacts) (t : Tick) : Guard :=
  .all [fact otherParentExerciseId "Vom Hindernis betroffener und anderer Elternteil dieses Kindes stehen rechtlich fest"
      f.affectedAndOtherLegalParentsIdentified,
    sameMatter f.scope f.preventedParent.scope otherParentExerciseId,
    .any [actualInability f.preventedParent, parentalCustodySuspended f.preventedParent t]]

def originalCareAllowsTemporarySoloExercise (f : OtherParentFacts) : Guard :=
  fact otherParentExerciseId "Ausgangssorge im geprüften Bereich stand beiden gemeinsam zu"
    (match f.priorSorge with
      | .joint => .yes | .otherSole | .unknown => .unknown | .disputed => .disputed | _ => .no)

def temporarySoloExerciseOfOtherParent (f : OtherParentFacts) (t : Tick) : Guard :=
  .all [preventedOrSuspendedParent f t, originalCareAllowsTemporarySoloExercise f,
    .deny (specifiedSoleCareBasis f.priorSorge soleCustodyExceptionId),
    .any [.deny (retainedPersonalCareWithinScope f.preventedParent t), actualInability f.preventedParent],
    fact otherParentExerciseId "Anderer Elternteil kann den konkreten Sorgebereich rechtlich ausüben"
      f.otherParentHasLegalExerciseCapacity]

def privilegedSoleCareBlocksTemporaryChange (f : OtherParentFacts) (t : Tick) : Guard :=
  .all [preventedOrSuspendedParent f t, specifiedSoleCareBasis f.priorSorge soleCustodyExceptionId]

def transferDutyDuringSuspension (f : OtherParentFacts) (t : Tick) : Guard :=
  .all [fact suspensionTransferId "Beide betroffenen rechtlichen Eltern desselben Kindes sind festgestellt"
      f.affectedAndOtherLegalParentsIdentified,
    sameMatter f.scope f.preventedParent.scope suspensionTransferId,
    specifiedSoleCareBasis f.priorSorge suspensionTransferId, parentalCustodySuspended f.preventedParent t,
    fact suspensionTransferId "Es besteht keine Aussicht auf Wegfall des Ruhensgrunds" f.noProspectSuspensionWillEnd,
    absent suspensionTransferId "Übertragung der Sorge auf den anderen Elternteil widerspricht dem Kindeswohl"
      f.transferContraryToChildWelfare]

def effectiveTransferDuringSuspension (f : OtherParentFacts) (t : Tick) : Guard :=
  .all [fact suspensionTransferId "Beide betroffenen rechtlichen Eltern sind festgestellt" f.affectedAndOtherLegalParentsIdentified,
    specifiedSoleCareBasis f.priorSorge suspensionTransferId,
    f.transferToOtherParentOrder.byCutoff suspensionTransferId
      "Wirksamer gerichtlicher Übertragungsbeschluss nach § 1678 Absatz 2 liegt für den anderen Elternteil vor" t]

inductive LossKind where
  | naturalDeath | removalOfCustody | declaredOrDeterminedDeath | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure CustodyLossFacts where
  scope : Scope := .entire
  cause : LossKind := .unknown
  bothLegalParentsIdentified : Evidence := .unknown
  survivingOrRemainingParentIsAlive : Evidence := .unknown
  priorSorge : CustodyBasis := .unknown
  actuallyDeceasedAt : Event := {}
  custodyWithdrawn : ScopeEvent := {}
  declaredDeath : DeclaredDeathFacts := {}
  transferContraryToChildWelfare : Evidence := .unknown
  transferToRemainingParentOrder : ScopeEvent := {}
  evidenceFormerParentAliveNow : Evidence := .unknown
  formerParentAppliedForTransferBack : ScopeEvent := {}
  hadConsideredScopeBeforeLegalDeath : Evidence := .unknown
  transferBackContraryToChildWelfare : Evidence := .unknown
  transferBackOrder : ScopeEvent := {}
  deriving Repr

def causeIs (f : CustodyLossFacts) (expected : LossKind) (source label : String) : Guard :=
  fact source label (match f.cause with
    | .unknown => .unknown | .disputed => .disputed | v => if v == expected then .yes else .no)

def actualDeath (f : CustodyLossFacts) (t : Tick) : Guard :=
  .all [causeIs f .naturalDeath jointDeathSuccessionId "Ausgangspunkt ist der tatsächliche Tod eines Elternteils",
    f.actuallyDeceasedAt.byCutoff jointDeathSuccessionId "Tatsächlicher Tod eines bisherigen Sorgeinhabers steht fest" t]

def courtRemovedCustody (f : CustodyLossFacts) (t : Tick) : Guard :=
  .all [causeIs f .removalOfCustody withdrawalCorrespondenceId "Ausgangspunkt ist eine gerichtliche Sorgeentziehung",
    f.custodyWithdrawn.byCutoff withdrawalCorrespondenceId "Gerichtliche Sorgeentziehung ist im konkret bezeichneten Umfang wirksam" t]

def legallyPresumedOrDeterminedDeath (f : CustodyLossFacts) (t : Tick) : Guard :=
  .all [causeIs f .declaredOrDeterminedDeath declaredDeathCorrespondenceId "Ausgangspunkt ist eine gerichtliche Todesentscheidung",
    custodyEndedByDeathDecision f.declaredDeath t]

def lossUnder1680 (f : CustodyLossFacts) (t : Tick) : Guard := .any [actualDeath f t, courtRemovedCustody f t]

def survivingParentContext (f : CustodyLossFacts) (source : String) : Guard :=
  .all [fact source "Beide rechtlichen Eltern desselben Kindes sind bestimmt" f.bothLegalParentsIdentified,
    fact source "Anderer Elternteil lebt im Beurteilungszeitpunkt" f.survivingOrRemainingParentIsAlive]

def correspondingRulesOnWithdrawal (f : CustodyLossFacts) (t : Tick) : Guard :=
  .all [survivingParentContext f withdrawalCorrespondenceId, courtRemovedCustody f t,
    .any [jointCustodyBasis f.priorSorge jointDeathSuccessionId, specifiedSoleCareBasis f.priorSorge soleDeathTransferId]]

def correspondingRulesOnDeclaredDeath (f : CustodyLossFacts) (t : Tick) : Guard :=
  .all [survivingParentContext f declaredDeathCorrespondenceId, legallyPresumedOrDeterminedDeath f t,
    .any [jointCustodyBasis f.priorSorge jointDeathSuccessionId, specifiedSoleCareBasis f.priorSorge soleDeathTransferId]]

def effectiveReturnOrderAfterDeclaredDeath (f : CustodyLossFacts) (t : Tick) : Guard :=
  .all [legallyPresumedOrDeterminedDeath f t,
    f.transferBackOrder.byCutoff transferBackToLivingParentId "Wirksamer Beschluss überträgt die Sorge zurück" t,
    precedes transferBackToLivingParentId "Wirksame Rückübertragung folgt zeitlich auf die gerichtliche Todesentscheidung"
      f.declaredDeath.decisionEffective f.transferBackOrder.occurred]

def automaticTransferUnder1680 (f : CustodyLossFacts) (t : Tick) : Guard :=
  .all [survivingParentContext f jointDeathSuccessionId, jointCustodyBasis f.priorSorge jointDeathSuccessionId,
    lossUnder1680 f t]

def courtTransferDutyUnder1680 (f : CustodyLossFacts) (t : Tick) : Guard :=
  .all [survivingParentContext f soleDeathTransferId, specifiedSoleCareBasis f.priorSorge soleDeathTransferId,
    lossUnder1680 f t, absent soleDeathTransferId "Übertragung auf den anderen Elternteil widerspricht dem Kindeswohl"
      f.transferContraryToChildWelfare]

def automaticTransferUnder1681 (f : CustodyLossFacts) (t : Tick) : Guard :=
  .all [survivingParentContext f declaredDeathCorrespondenceId, jointCustodyBasis f.priorSorge jointDeathSuccessionId,
    legallyPresumedOrDeterminedDeath f t, .deny (effectiveReturnOrderAfterDeclaredDeath f t)]

def courtTransferDutyUnder1681 (f : CustodyLossFacts) (t : Tick) : Guard :=
  .all [survivingParentContext f declaredDeathCorrespondenceId, specifiedSoleCareBasis f.priorSorge soleDeathTransferId,
    legallyPresumedOrDeterminedDeath f t,
    absent soleDeathTransferId "Übertragung auf den anderen Elternteil widerspricht dem Kindeswohl" f.transferContraryToChildWelfare,
    .deny (effectiveReturnOrderAfterDeclaredDeath f t)]

def courtTransferAfterLossEffective (f : CustodyLossFacts) (t : Tick) : Guard :=
  let operativeLoss := match f.cause with
    | .naturalDeath => f.actuallyDeceasedAt
    | .removalOfCustody => f.custodyWithdrawn.occurred
    | .declaredOrDeterminedDeath => f.declaredDeath.decisionEffective
    | _ => {}
  .all [survivingParentContext f soleDeathTransferId, specifiedSoleCareBasis f.priorSorge soleDeathTransferId,
    .any [lossUnder1680 f t, legallyPresumedOrDeterminedDeath f t],
    f.transferToRemainingParentOrder.byCutoff soleDeathTransferId
      "Wirksamer gerichtlicher Beschluss hat Sorge im bezeichneten Umfang auf den anderen Elternteil übertragen" t,
    precedes soleDeathTransferId "Wirksame Übertragung folgt auf das dafür maßgebliche Verlustereignis"
      operativeLoss f.transferToRemainingParentOrder.occurred,
    .deny (effectiveReturnOrderAfterDeclaredDeath f t)]

def transferBackDuty (f : CustodyLossFacts) (t : Tick) : Guard :=
  .all [legallyPresumedOrDeterminedDeath f t,
    fact transferBackToLivingParentId "Für tot erklärter Elternteil lebt nach rechtlich belegter Feststellung noch"
      f.evidenceFormerParentAliveNow,
    fact transferBackToLivingParentId "Genau dieser Sorgerechtsumfang stand ihm vor dem angenommenen Todeszeitpunkt zu"
      f.hadConsideredScopeBeforeLegalDeath,
    f.formerParentAppliedForTransferBack.byCutoff transferBackToLivingParentId
      "Betroffener Elternteil hat die Rückübertragung für den bezeichneten Bereich beantragt" t,
    absent transferBackToLivingParentId "Die Rückübertragung dieses Umfangs widerspricht dem Kindeswohl"
      f.transferBackContraryToChildWelfare]

def transferBackEffective (f : CustodyLossFacts) (t : Tick) : Guard :=
  effectiveReturnOrderAfterDeclaredDeath f t

inductive ResidenceAuthoritySource where
  | from1678 (history : OtherParentFacts)
  | from1680 (history : CustodyLossFacts)
  | from1681 (history : CustodyLossFacts)
  | other | unknown | disputed
  deriving Repr

inductive HouseholdConnection where
  | spouse | civilPartner | adultWithContactRight1685One | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure StayFacts where
  authoritySource : ResidenceAuthoritySource := .unknown
  authorityRefersToSameChildAndParent : Evidence := .unknown
  authorityStillIncludesResidence : Evidence := .unknown
  connection : HouseholdConnection := .unknown
  legalAdultContactEntitlement1685One : Evidence := .unknown
  childSharedHouseholdLongPeriod : Evidence := .unknown
  householdWithOtherParentAndThisPerson : Evidence := .unknown
  parentIntendsToRemoveChild : Evidence := .unknown
  courtProceedsExOfficio : Evidence := .unknown
  designatedPersonApplied : Evidence := .unknown
  removingWouldEndangerChildNow : Evidence := .unknown
  stayOrder : ScopeEvent := {}
  deriving Repr

private def regulatesResidence (scope : Scope) (includes : Evidence) (source : String) : Guard :=
  fact source "Bezeichneter Sorgebereich umfasst das Aufenthaltsbestimmungsrecht" (match scope with
    | .entire | .personal | .residenceDetermination => .yes
    | .specified _ => includes | .property => .no)

def nowSoleResidenceAuthority (f : StayFacts) (t : Tick) : Guard :=
  let covered := match f.authoritySource with
      | .from1678 history => .all [regulatesResidence history.scope f.authorityStillIncludesResidence spouseStayOrderId,
          .any [temporarySoloExerciseOfOtherParent history t, effectiveTransferDuringSuspension history t]]
      | .from1680 history => .all [regulatesResidence history.scope f.authorityStillIncludesResidence spouseStayOrderId,
          .any [automaticTransferUnder1680 history t,
            .all [lossUnder1680 history t, courtTransferAfterLossEffective history t]]]
      | .from1681 history => .all [regulatesResidence history.scope f.authorityStillIncludesResidence spouseStayOrderId,
          .any [automaticTransferUnder1681 history t,
            .all [legallyPresumedOrDeterminedDeath history t, courtTransferAfterLossEffective history t]]]
      | .other => .bottom
      | .unknown => fact spouseStayOrderId "Sorgerechtsgrundlage für das Aufenthaltsbestimmungsrecht steht fest" .unknown
      | .disputed => fact spouseStayOrderId "Sorgerechtsgrundlage für das Aufenthaltsbestimmungsrecht ist widersprüchlich" .disputed
  .all [covered,
    fact spouseStayOrderId "Gerade der wegnehmende Elternteil übt nun die Sorge für dieses Kind aus"
      f.authorityRefersToSameChildAndParent,
    fact spouseStayOrderId "Sein Recht zur alleinigen Aufenthaltsbestimmung besteht weiterhin"
      f.authorityStillIncludesResidence]

def stayAgainstRemovalBase (f : StayFacts) (t : Tick) : Guard :=
  .all [nowSoleResidenceAuthority f t,
    fact spouseStayOrderId "Das Kind hat bereits längere Zeit in diesem Haushalt gelebt" f.childSharedHouseholdLongPeriod,
    fact spouseStayOrderId "Haushalt wurde mit dem anderen Elternteil und gerade dieser Bezugsperson geteilt"
      f.householdWithOtherParentAndThisPerson,
    fact spouseStayOrderId "Sorgeberechtigter Elternteil will das Kind von der Bezugsperson wegnehmen"
      f.parentIntendsToRemoveChild,
    .any [fact spouseStayOrderId "Gericht handelt von Amts wegen" f.courtProceedsExOfficio,
      fact spouseStayOrderId "Die rechtlich bezeichnete Bezugsperson hat den Antrag gestellt" f.designatedPersonApplied],
    fact spouseStayOrderId "Die Wegnahme gefährdet gegenwärtig das Kindeswohl" f.removingWouldEndangerChildNow]

def spouseStayAllowed (f : StayFacts) (t : Tick) : Guard :=
  .all [stayAgainstRemovalBase f t,
    fact spouseStayOrderId "Betroffene Bezugsperson ist der Ehegatte des früheren Haushaltselternteils" (match f.connection with
      | .spouse => .yes | .unknown => .unknown | .disputed => .disputed | _ => .no)]

def analogousStayAllowed (f : StayFacts) (t : Tick) : Guard :=
  let connection := match f.connection with
    | .civilPartner => fact otherStayOrderId "Bezugsperson ist Lebenspartner des früheren Haushaltselternteils" .yes
    | .adultWithContactRight1685One =>
      fact otherStayOrderId "Volljährige Bezugsperson hat genau das Umgangsrecht nach § 1685 Absatz 1" f.legalAdultContactEntitlement1685One
    | .unknown => fact otherStayOrderId "Rechtlich einschlägige Beziehung zur Bezugsperson steht fest" .unknown
    | .disputed => fact otherStayOrderId "Rechtlich einschlägige Beziehung zur Bezugsperson ist widersprüchlich" .disputed
    | _ => .bottom
  .all [stayAgainstRemovalBase f t, connection]

def stayWithConnectionEffective (f : StayFacts) (t : Tick) : Guard :=
  .all [f.stayOrder.byCutoff spouseStayOrderId "Gerichtliche Verbleibensanordnung ist im konkret bezeichneten Umfang wirksam" t,
    fact spouseStayOrderId "Die Kindeswohlgefährdung bei Wegnahme dauert an" f.removingWouldEndangerChildNow]

private def branch (subject id : String) (sources : List String) (outcome : String) (guard : Guard) (atTime : Option Tick := none) :
    Branch String := { id, sources, subject, outcome, guard, eventAt := atTime }

def separationBranches (s : String) (f : SeparationFacts) (t : Tick) : List (Branch String) :=
  let jointRoute := .all [jointApplicationPossible f,
    f.filedSoleCustodyApplication.byCutoff jointDispositionId "Antrag auf Umfang der Alleinsorge ist gestellt" t]
  let paternalRoute := .all [paternalApplicationPossible f,
    f.filedSoleCustodyApplication.byCutoff maternalDispositionId "Vater hat die bezeichnete Alleinsorge beantragt" t]
  [branch s "joint-custody-application" [jointApplicationId] "Ein Elternteil kann bei bestehender gemeinsamer Sorge die bezeichnete Alleinsorge beantragen"
      (jointApplicationPossible f),
    branch s "joint-consent-path" [jointConsentId] "Zustimmung und Widerspruchslage tragen die Bewilligungsalternative der gemeinsamen Sorge"
      (.all [jointRoute, consentPathJoint f t]),
    branch s "joint-best-welfare-path" [jointBestWelfareId] "Kindeswohlprognose trägt die Aufhebung der gemeinsamen Sorge und die Übertragung"
      (.all [jointRoute, bestWelfarePathJoint f]),
    branch s "joint-application-to-be-granted" [jointDispositionId, otherRulesId]
      "Dem Antrag bei ursprünglicher gemeinsamer Sorge ist im beantragten Umfang stattzugeben" (jointApplicationMustBeGranted f t),
    branch s "paternal-custody-application" [fatherApplicationId] "Vater kann bei bisheriger Alleinsorge der Mutter nach § 1626a Absatz 3 die bezeichnete Alleinsorge beantragen"
      (paternalApplicationPossible f),
    branch s "maternal-consent-path" [maternalConsentId] "Zustimmung der Mutter, Kindeswohl und Widerspruchslage tragen diese Bewilligungsalternative"
      (.all [paternalRoute, consentPathMaternal f t]),
    branch s "paternal-best-welfare-path" [paternalBestWelfareId]
      "Gemeinsame Sorge kommt nicht in Betracht und die Übertragung auf den Vater entspricht dem Kindeswohl am besten"
      (.all [paternalRoute, bestWelfarePathMaternal f]),
    branch s "paternal-application-to-be-granted" [maternalDispositionId, otherRulesId]
      "Dem Antrag des Vaters bei bisheriger Alleinsorge der Mutter ist im bezeichneten Umfang stattzugeben"
      (paternalApplicationMustBeGranted f t),
    branch s "fictional-paternal-application" [adoptionSuspensionId]
      "Der Antrag des Vaters auf gemeinsame Sorge gilt als Antrag nach § 1671 Absatz 2" (adoptiveConsentApplicationFiction f t),
    branch s "fictional-application-to-be-granted" [adoptionSuspensionId, adoptionDispositionId, otherRulesId]
      "Dem fingierten Antrag ist bei belegt fehlendem Kindeswohlwiderspruch stattzugeben"
      (fictionalPaternalApplicationMustBeGranted f t),
    branch s "different-statutory-arrangement" [otherRulesId] "Zwingende andere Sorgerechtsregelung schließt die Stattgabe in diesem Umfang aus"
      (.all [.any [jointRoute, paternalRoute, adoptiveConsentApplicationFiction f t], otherStatutoryArrangementBlocks f]),
    branch s "sole-custody-order-effective" [jointApplicationId, maternalDispositionId, adoptionDispositionId]
      "Die Alleinsorge ist tatsächlich durch wirksamen gerichtlichen Beschluss im bezeichneten Umfang übertragen"
      (actualSoleCustodyTransfer f t) f.soleCustodyTransferOrder.occurred.time]

def suspensionBranches (s : String) (f : SuspensionFacts) (t : Tick) : List (Branch String) :=
  [branch s "incapacity-suspension" [incapablePauseId] "Elterliche Sorge ruht in diesem Bereich wegen Geschäftsunfähigkeit"
      (incapacitySuspends f),
    branch s "limited-capacity-suspension" [limitedPauseId] "Elterliche Sorge ruht im Ausgangspunkt aufgrund beschränkter Geschäftsfähigkeit"
      (limitedCapacitySuspends f),
    branch s "personal-care-limited-parent" [limitedPersonalCareId]
      "Beschränkt geschäftsfähigem Elternteil steht die bezeichnete Personensorge neben dem gesetzlichen Vertreter zu"
      (retainedPersonalCareWithinScope f t),
    branch s "non-representation-limited-parent" [limitedNoRepresentationId]
      "Beschränkt geschäftsfähiger Elternteil ist selbst nicht zur Vertretung des Kindes berechtigt"
      (parentLacksRepresentationUnder1673 f),
    branch s "minor-parent-opinion-priority" [minorOpinionId]
      "Bei Meinungsverschiedenheit geht die Meinung des minderjährigen Elternteils gegenüber Vormund oder Pfleger vor"
      (minorParentOpinionPrevails f t),
    branch s "alternative-dispute-rules" [disputeReferenceId]
      "Bei dieser Meinungsverschiedenheit gelten Einigungsversuch und gerichtliche Entscheidung nach § 1627 Satz 2 und § 1628"
      (alternativeDisputeRulesApply f t),
    branch s "alternative-court-decision" [disputeReferenceId]
      "Die Bedingungen der gerichtlichen Einzelfallentscheidung nach § 1628 sind im bezeichneten Streit belegt"
      (alternativeCourtDecisionPossible f t),
    branch s "judicial-factual-suspension" [factualPauseId] "Die tatsächlich begründete gerichtlich festgestellte Suspendierung wirkt fort"
      (factualSuspensionNow f t) f.factualSuspensionFinding.occurred.time,
    branch s "judicial-factual-revival" [factualRevivalId] "Nach gerichtlicher Feststellung ist der tatsächliche Ruhensgrund in dieser Sache entfallen"
      (courtFoundFactualRevival f t) f.factualRevivalFinding.occurred.time,
    branch s "confidential-birth-suspension" [confidentialPauseId] "Für das vertraulich geborene Kind ruht die bezeichnete Sorge"
      (confidentialSuspensionNow f t) f.confidentialBirthConfirmed.time,
    branch s "confidential-birth-revival" [confidentialRevivalId]
      "Gerichtlich festgestellte Angaben für den Geburtseintrag lassen diesen Ruhensgrund enden"
      (courtFoundConfidentialRevival f t) f.courtFoundParentProvidedRequiredData.occurred.time,
    branch s "exercise-revived-after-court-finding" [factualRevivalId, confidentialRevivalId, cannotExerciseWhilePausedId]
      "Nach Wegfall des gerichtlich geprüften Ruhensgrunds und bei Fehlen weiterer Ruhensgründe lebt die Ausübung wieder auf"
      (exerciseRevivedAfterCourtFinding f t),
    branch s "bar-on-exercising-suspended-parental-care" [cannotExerciseWhilePausedId, limitedPersonalCareId]
      "Elternteil hat im bezeichneten Umfang während des Ruhens keine Ausübungsbefugnis"
      (exerciseBarWhileSuspended f t)]

def otherParentBranches (s : String) (f : OtherParentFacts) (t : Tick) : List (Branch String) :=
  [branch s "other-parent-solo-exercise" [otherParentExerciseId] "Der andere Elternteil übt die zuvor gemeinsame Sorge allein aus"
      (temporarySoloExerciseOfOtherParent f t),
    branch s "sole-custody-exception" [soleCustodyExceptionId]
      "Bisherige Alleinsorge nach § 1626a Absatz 3 oder § 1671 sperrt die vorübergehende Alleinausübung des anderen Elternteils"
      (privilegedSoleCareBlocksTemporaryChange f t),
    branch s "court-must-transfer-under-suspension" [suspensionTransferId]
      "Das Familiengericht hat bei dieser voraussetzungsgemäß fortdauernden Ruhenslage die Sorge auf den anderen Elternteil zu übertragen"
      (transferDutyDuringSuspension f t),
    branch s "transfer-under-suspension-effective" [suspensionTransferId]
      "Der gerichtliche Übertragungsbeschluss zugunsten des anderen Elternteils ist wirksam"
      (effectiveTransferDuringSuspension f t) f.transferToOtherParentOrder.occurred.time]

def custodyLossBranches (s : String) (f : CustodyLossFacts) (t : Tick) : List (Branch String) :=
  [branch s "declared-death-decision-effective" [deathTimeEndsCustodyId]
      "Die gerichtliche Todesentscheidung ist seit der ausgewiesenen Zeitmarke wirksam"
      (.all [causeIs f .declaredOrDeterminedDeath deathTimeEndsCustodyId "Gerichtliche Todesentscheidung ist die geprüfte Verlustursache",
        deathDecisionEffective f.declaredDeath t]) f.declaredDeath.decisionEffective.time,
    branch s "declared-death-ends-custody" [deathTimeEndsCustodyId]
      "Die wirksame gerichtliche Todesentscheidung belegt nach § 1677 das Sorgeende zum ausgewiesenen rechtlichen Todeszeitpunkt"
      (legallyPresumedOrDeterminedDeath f t) f.declaredDeath.legalDeathAt,
    branch s "surviving-parent-automatic" [jointDeathSuccessionId] "Aus bisheriger gemeinsamer Sorge folgt der Sorgeübergang auf den anderen Elternteil"
      (automaticTransferUnder1680 f t),
    branch s "surviving-parent-court-duty" [soleDeathTransferId] "Bei vorheriger Alleinsorge hat das Familiengericht die Sorge auf den anderen Elternteil zu übertragen"
      (courtTransferDutyUnder1680 f t),
    branch s "custody-withdrawal-correspondence" [withdrawalCorrespondenceId]
      "Die Regeln nach § 1680 Absatz 1 oder 2 prüfen den Sorgeübergang entsprechend im Umfang der Sorgeentziehung"
      (correspondingRulesOnWithdrawal f t) f.custodyWithdrawn.occurred.time,
    branch s "declared-death-correspondence" [declaredDeathCorrespondenceId]
      "Die Regeln nach § 1680 Absatz 1 oder 2 sind nach der wirksamen gerichtlichen Todesentscheidung entsprechend anzuwenden"
      (correspondingRulesOnDeclaredDeath f t) f.declaredDeath.decisionEffective.time,
    branch s "declared-death-automatic" [declaredDeathCorrespondenceId, jointDeathSuccessionId]
      "Bei gemeinsamer Sorge ist der Übergang entsprechend § 1680 Absatz 1 nachgewiesen. Die Zeitmarke bezeichnet die Wirksamkeit der gerichtlichen Todesentscheidung"
      (automaticTransferUnder1681 f t) f.declaredDeath.decisionEffective.time,
    branch s "declared-death-court-duty" [declaredDeathCorrespondenceId, soleDeathTransferId]
      "Entsprechend § 1680 Absatz 2 hat das Familiengericht bei gerichtlicher Todesentscheidung die bisherige Alleinsorge zu übertragen"
      (courtTransferDutyUnder1681 f t),
    branch s "loss-court-transfer-effective" [soleDeathTransferId, withdrawalCorrespondenceId, declaredDeathCorrespondenceId]
      "Gerichtlich übertragene Sorge zugunsten des anderen Elternteils besteht im bezeichneten Umfang"
      (courtTransferAfterLossEffective f t) f.transferToRemainingParentOrder.occurred.time,
    branch s "returning-parent-transfer-duty" [transferBackToLivingParentId]
      "Auf Antrag ist die Sorge im historisch zustehenden Umfang auf den noch lebenden Elternteil zurückzuübertragen"
      (transferBackDuty f t),
    branch s "returning-parent-court-transfer-effective" [transferBackToLivingParentId]
      "Der gerichtliche Beschluss zur Rückübertragung der Sorge ist wirksam"
      (transferBackEffective f t) f.transferBackOrder.occurred.time]

def householdStayBranches (s : String) (f : StayFacts) (t : Tick) : List (Branch String) :=
  [branch s "stay-with-spouse" [spouseStayOrderId]
      "Das Familiengericht kann den Verbleib beim Ehegatten anordnen, solange die Wegnahmegefährdung besteht"
      (spouseStayAllowed f t),
    branch s "stay-with-other-connection" [otherStayOrderId]
      "Das Familiengericht kann den Verbleib bei der bezeichneten weiteren Bezugsperson anordnen"
      (analogousStayAllowed f t),
    branch s "household-stay-order-effective" [spouseStayOrderId, otherStayOrderId]
      "Die gerichtliche Verbleibensanordnung gilt während der Wegnahmegefährdung im bezeichneten Umfang"
      (stayWithConnectionEffective f t) f.stayOrder.occurred.time]

private def scopeAt (t : Tick) : ScopeEvent := { occurred := Event.known t, coversConsideredScope := .yes }
private def noScopeEvent : ScopeEvent := { occurred := noEvent, coversConsideredScope := .no }

private def jointConsensual : SeparationFacts := {
  scope := .personal, twoLegalParentsAndSameChild := .yes, parentApplying := .mother,
  liveApartNotMerelyTemporary := .yes, basis := .joint, otherParentConsented := Event.known 11,
  childAtLeastFourteenAtReferenceTime := .yes, childOpposedTransfer := noEvent,
  endingJointAndGrantingTransferBest := .no, transferContraryToChildWelfare := .no, jointCustodyAvailable := .yes,
  grantingFatherCustodyBest := .no, filedSoleCustodyApplication := scopeAt 10,
  mothersCustodySuspendedBy1751 := noScopeEvent, filedPaternalJointApplication1626aTwo := noScopeEvent,
  otherStatutoryArrangementRequired := .no, soleCustodyTransferOrder := scopeAt 18 }

private def oppositionAtFourteen : SeparationFacts := { jointConsensual with childOpposedTransfer := Event.known 12 }

private def oppositionBeforeFourteen : SeparationFacts := {
  oppositionAtFourteen with childAtLeastFourteenAtReferenceTime := .no }

private def bestDespiteOpposition : SeparationFacts := { oppositionAtFourteen with endingJointAndGrantingTransferBest := .yes }

private def fatherAndMotherConsent : SeparationFacts := {
  jointConsensual with parentApplying := .father, basis := .motherSole1626aThree }

private def paternalConsentContrary : SeparationFacts := { fatherAndMotherConsent with transferContraryToChildWelfare := .yes }

private def fatherBestSolution : SeparationFacts := {
  fatherAndMotherConsent with
  otherParentConsented := noEvent, jointCustodyAvailable := .no, grantingFatherCustodyBest := .yes }

private def adoptionWithJointPetition : SeparationFacts := {
  fatherBestSolution with
  liveApartNotMerelyTemporary := .unknown, filedSoleCustodyApplication := noScopeEvent,
  mothersCustodySuspendedBy1751 := scopeAt 9, filedPaternalJointApplication1626aTwo := scopeAt 10 }

private def limitedMinor : SuspensionFacts := {
  scope := .personal, aroseForLegalCustodian := .yes, parentCapacityNow := .limited, parentIsMinorNow := .yes,
  statutoryRepresentative := .guardian, specifiedAreaIsPersonal := .no, disputeOnPersonalCare := .yes,
  courtMayResolveSpecificDispute := {
    jointCustodyInMatter := .yes, matterKind := .individual,
    substantialImportanceToChild := .yes, parentsUnableToAgree := .yes, legallyEffectiveApplicationByParent := .yes },
  actualInabilityToExerciseNow := .no, factualSuspensionFinding := noScopeEvent, factualRevivalFinding := noScopeEvent,
  confidentialBirthConfirmed := noEvent, courtFoundParentProvidedRequiredData := noScopeEvent,
  otherLegallyEffectiveSuspension := noScopeEvent, effectsOfOtherSuspensionContinue := .no }

private def legalIncapacity : SuspensionFacts := { limitedMinor with parentCapacityNow := .incapable }

private def ordinaryInability : SuspensionFacts := {
  limitedMinor with
  parentCapacityNow := .capable, parentIsMinorNow := .no, statutoryRepresentative := .otherParent,
  actualInabilityToExerciseNow := .yes, disputeOnPersonalCare := .no }

private def factualOrderAndLaterRevival : SuspensionFacts := {
  ordinaryInability with
  actualInabilityToExerciseNow := .no, factualSuspensionFinding := scopeAt 10, factualRevivalFinding := scopeAt 20 }

private def noRevival : SuspensionFacts := { factualOrderAndLaterRevival with factualRevivalFinding := noScopeEvent }

private def confBirth : SuspensionFacts := {
  ordinaryInability with
  actualInabilityToExerciseNow := .no,
  confidentialBirthConfirmed := Event.known 6, courtFoundParentProvidedRequiredData := scopeAt 16 }

private def jointTemporaryInability : OtherParentFacts := {
  scope := .personal, affectedAndOtherLegalParentsIdentified := .yes, priorSorge := .joint,
  preventedParent := ordinaryInability, otherParentHasLegalExerciseCapacity := .yes,
  noProspectSuspensionWillEnd := .no, transferContraryToChildWelfare := .no, transferToOtherParentOrder := noScopeEvent }

private def soleTemporaryInability : OtherParentFacts := { jointTemporaryInability with priorSorge := .motherSole1626aThree }

private def prolongedSoleSuspension : OtherParentFacts := {
  soleTemporaryInability with
  priorSorge := .soleTransfer1671, preventedParent := noRevival, noProspectSuspensionWillEnd := .yes,
  transferToOtherParentOrder := scopeAt 23 }

private def proposedDeath : DeclaredDeathFacts := {
  kind := .formallyDeclared, decisionEffective := Event.known 17, consideredPersonAndScopeMatched := .yes,
  legalDeathAt := some 9 }

private def actualParentsDeath : CustodyLossFacts := {
  scope := .residenceDetermination, cause := .naturalDeath, bothLegalParentsIdentified := .yes,
  survivingOrRemainingParentIsAlive := .yes, priorSorge := .joint, actuallyDeceasedAt := Event.known 13,
  custodyWithdrawn := noScopeEvent, declaredDeath := { kind := .other, decisionEffective := noEvent },
  transferContraryToChildWelfare := .no, transferToRemainingParentOrder := noScopeEvent,
  evidenceFormerParentAliveNow := .no, formerParentAppliedForTransferBack := noScopeEvent,
  hadConsideredScopeBeforeLegalDeath := .yes, transferBackContraryToChildWelfare := .no, transferBackOrder := noScopeEvent }

private def actualSoleDeath : CustodyLossFacts := {
  actualParentsDeath with priorSorge := .soleTransfer1671, transferToRemainingParentOrder := scopeAt 19 }

private def withdrawnProperty : CustodyLossFacts := {
  actualParentsDeath with
  scope := .property, cause := .removalOfCustody, custodyWithdrawn := scopeAt 15,
  actuallyDeceasedAt := noEvent }

private def declaredJointDeath : CustodyLossFacts := {
  actualParentsDeath with cause := .declaredOrDeterminedDeath, actuallyDeceasedAt := noEvent, declaredDeath := proposedDeath }

private def declaredSoleDeath : CustodyLossFacts := { declaredJointDeath with priorSorge := .motherSole1626aThree }

private def presumedDeceasedStillAlive : CustodyLossFacts := {
  declaredJointDeath with
  evidenceFormerParentAliveNow := .yes, formerParentAppliedForTransferBack := scopeAt 19,
  transferBackOrder := scopeAt 23 }

private def spouseStay : StayFacts := {
  authoritySource := .from1680 actualParentsDeath, authorityRefersToSameChildAndParent := .yes,
  authorityStillIncludesResidence := .yes, connection := .spouse, legalAdultContactEntitlement1685One := .no,
  childSharedHouseholdLongPeriod := .yes, householdWithOtherParentAndThisPerson := .yes,
  parentIntendsToRemoveChild := .yes, courtProceedsExOfficio := .no, designatedPersonApplied := .yes,
  removingWouldEndangerChildNow := .yes, stayOrder := scopeAt 18 }

private def lifePartnerStay : StayFacts := { spouseStay with connection := .civilPartner }

private def otherAdultStay : StayFacts := {
  spouseStay with connection := .adultWithContactRight1685One, legalAdultContactEntitlement1685One := .yes }

private def unresolved (g : Guard) : Bool := !g.established true && !g.established false

theorem jointSeparationPathCases :
    (jointApplicationMustBeGranted jointConsensual 16).established = true ∧
    (jointApplicationMustBeGranted oppositionAtFourteen 16).established false = true ∧
    (jointApplicationMustBeGranted oppositionBeforeFourteen 16).established = true ∧
    (jointApplicationMustBeGranted bestDespiteOpposition 16).established = true ∧
    (jointApplicationMustBeGranted { bestDespiteOpposition with otherStatutoryArrangementRequired := .yes } 16).established false = true ∧
    (jointApplicationPossible { jointConsensual with liveApartNotMerelyTemporary := .no }).established false = true ∧
    (actualSoleCustodyTransfer jointConsensual 16).established false = true ∧
    (actualSoleCustodyTransfer jointConsensual 18).established = true := by decide

theorem maternalAndAdoptionPathCases :
    (paternalApplicationMustBeGranted fatherAndMotherConsent 16).established = true ∧
    (paternalApplicationMustBeGranted paternalConsentContrary 16).established false = true ∧
    (paternalApplicationMustBeGranted fatherBestSolution 16).established = true ∧
    (paternalApplicationMustBeGranted { fatherBestSolution with jointCustodyAvailable := .yes } 16).established false = true ∧
    (adoptiveConsentApplicationFiction adoptionWithJointPetition 16).established = true ∧
    (fictionalPaternalApplicationMustBeGranted adoptionWithJointPetition 16).established = true ∧
    unresolved (fictionalPaternalApplicationMustBeGranted { adoptionWithJointPetition with
      transferContraryToChildWelfare := .unknown } 16) = true := by decide

theorem limitedParentAndDisagreementCases :
    (incapacitySuspends legalIncapacity).established = true ∧
    (exerciseBarWhileSuspended legalIncapacity 16).established = true ∧
    (limitedCapacitySuspends limitedMinor).established = true ∧
    (limitedParentSharesPersonalCare limitedMinor 16).established = true ∧
    (parentLacksRepresentationUnder1673 limitedMinor).established = true ∧
    (exerciseBarWhileSuspended limitedMinor 16).established false = true ∧
    (exerciseBarWhileSuspended { limitedMinor with scope := .property } 16).established = true ∧
    (minorParentOpinionPrevails limitedMinor 16).established = true ∧
    (minorParentOpinionPrevails { limitedMinor with statutoryRepresentative := .otherParent } 16).established false = true ∧
    (alternativeCourtDecisionPossible { limitedMinor with statutoryRepresentative := .otherParent } 16).established = true := by decide

theorem factualAndConfidentialTimingCases :
    (actualInability ordinaryInability).established = true ∧
    (factualSuspensionNow ordinaryInability 16).established false = true ∧
    (factualSuspensionNow factualOrderAndLaterRevival 9).established false = true ∧
    (factualSuspensionNow factualOrderAndLaterRevival 18).established = true ∧
    (courtFoundFactualRevival factualOrderAndLaterRevival 20).established = true ∧
    (exerciseRevivedAfterCourtFinding factualOrderAndLaterRevival 20).established = true ∧
    (exerciseRevivedAfterCourtFinding { factualOrderAndLaterRevival with parentCapacityNow := .incapable } 20).established false = true ∧
    (confidentialSuspensionNow confBirth 15).established = true ∧
    (courtFoundConfidentialRevival confBirth 16).established = true ∧
    (confidentialSuspensionNow confBirth 16).established false = true := by decide

theorem otherParentCareCases :
    (temporarySoloExerciseOfOtherParent jointTemporaryInability 16).established = true ∧
    (temporarySoloExerciseOfOtherParent { jointTemporaryInability with preventedParent := limitedMinor } 16).established false = true ∧
    (temporarySoloExerciseOfOtherParent { jointTemporaryInability with preventedParent := { limitedMinor with
      actualInabilityToExerciseNow := .yes } } 16).established = true ∧
    (privilegedSoleCareBlocksTemporaryChange soleTemporaryInability 16).established = true ∧
    (temporarySoloExerciseOfOtherParent soleTemporaryInability 16).established false = true ∧
    (transferDutyDuringSuspension soleTemporaryInability 16).established false = true ∧
    (transferDutyDuringSuspension prolongedSoleSuspension 16).established = true ∧
    (transferDutyDuringSuspension { prolongedSoleSuspension with noProspectSuspensionWillEnd := .no } 16).established false = true ∧
    (effectiveTransferDuringSuspension prolongedSoleSuspension 22).established false = true ∧
    (effectiveTransferDuringSuspension prolongedSoleSuspension 23).established = true ∧
    (temporarySoloExerciseOfOtherParent { jointTemporaryInability with
      otherParentHasLegalExerciseCapacity := .no } 16).established false = true := by decide

theorem actualDeathAndWithdrawalCases :
    (automaticTransferUnder1680 actualParentsDeath 12).established false = true ∧
    (automaticTransferUnder1680 actualParentsDeath 13).established = true ∧
    (automaticTransferUnder1680 actualSoleDeath 16).established false = true ∧
    (courtTransferDutyUnder1680 actualSoleDeath 16).established = true ∧
    (courtTransferDutyUnder1680 { actualSoleDeath with transferContraryToChildWelfare := .yes } 16).established false = true ∧
    (courtTransferAfterLossEffective actualSoleDeath 18).established false = true ∧
    (courtTransferAfterLossEffective actualSoleDeath 19).established = true ∧
    (courtTransferAfterLossEffective { actualSoleDeath with transferToRemainingParentOrder := scopeAt 12 }
      19).established false = true ∧
    (correspondingRulesOnWithdrawal withdrawnProperty 16).established = true ∧
    (automaticTransferUnder1680 withdrawnProperty 16).established = true ∧
    (automaticTransferUnder1680 { withdrawnProperty with
      scope := .residenceDetermination,
      custodyWithdrawn := { withdrawnProperty.custodyWithdrawn with coversConsideredScope := .no } } 16).established false = true := by decide

theorem declaredDeathAndReturnCases :
    (custodyEndedByDeathDecision proposedDeath 10).established false = true ∧
    (custodyEndedByDeathDecision proposedDeath 17).established = true ∧
    unresolved (custodyEndedByDeathDecision { proposedDeath with legalDeathAt := some 19 } 20) = true ∧
    (automaticTransferUnder1681 declaredJointDeath 17).established = true ∧
    ((custodyLossBranches "Kind" declaredJointDeath 17).find? (fun b => b.id == "declared-death-ends-custody")
      |>.bind (·.eventAt)) = some 9 ∧
    ((custodyLossBranches "Kind" declaredJointDeath 17).find? (fun b => b.id == "declared-death-decision-effective")
      |>.bind (·.eventAt)) = some 17 ∧
    ((custodyLossBranches "Kind" declaredJointDeath 17).find? (fun b => b.id == "declared-death-automatic")
      |>.bind (·.eventAt)) = some 17 ∧
    ((custodyLossBranches "Kind" declaredJointDeath 10).find? (fun b => b.id == "declared-death-automatic")
      |>.map Branch.supported) = some false ∧
    (automaticTransferUnder1681 declaredSoleDeath 17).established false = true ∧
    (courtTransferDutyUnder1681 declaredSoleDeath 17).established = true ∧
    (transferBackDuty presumedDeceasedStillAlive 20).established = true ∧
    (transferBackEffective presumedDeceasedStillAlive 22).established false = true ∧
    (transferBackEffective presumedDeceasedStillAlive 23).established = true ∧
    (transferBackEffective { presumedDeceasedStillAlive with transferBackOrder := scopeAt 16 } 23).established false = true ∧
    (automaticTransferUnder1681 presumedDeceasedStillAlive 23).established false = true := by decide

theorem householdStayCases :
    (spouseStayAllowed spouseStay 12).established false = true ∧
    (spouseStayAllowed spouseStay 16).established = true ∧
    (analogousStayAllowed lifePartnerStay 16).established = true ∧
    (analogousStayAllowed otherAdultStay 16).established = true ∧
    (analogousStayAllowed { otherAdultStay with legalAdultContactEntitlement1685One := .no } 16).established false = true ∧
    (spouseStayAllowed { spouseStay with authoritySource := .from1680 withdrawnProperty } 16).established false = true ∧
    (spouseStayAllowed { spouseStay with authoritySource := .other } 16).established false = true ∧
    (stayWithConnectionEffective spouseStay 17).established false = true ∧
    (stayWithConnectionEffective spouseStay 18).established = true ∧
    (stayWithConnectionEffective { spouseStay with removingWouldEndangerChildNow := .no } 20).established false = true := by decide

/-- Die Ausnahmeklausel des § 1678 Absatz 1 verhindert den Wechsel der
    Ausübung im konkret geprüften Bereich trotz einer belegten Verhinderung. -/
theorem privilegedSoleCareRefutesTemporaryExercise (f : OtherParentFacts) (t : Tick) :
    (privilegedSoleCareBlocksTemporaryChange f t).Holds true → (temporarySoloExerciseOfOtherParent f t).Holds false := by
  intro blocked
  exact Or.inr (Or.inr (Or.inl blocked.2))

private def demo (id description : String) (findings : List (Branch String)) (t : Tick := 20) : PackageCase :=
  { id, description, findings, asOf := some t }

private def separationCase (id text : String) (f : SeparationFacts) (t : Tick := 16) : PackageCase :=
  demo id text (separationBranches ("Beantragter Sorgewechsel für Kind K · " ++ f.scope.description) f t) t

private def suspensionCase (id text : String) (f : SuspensionFacts) (t : Tick := 16) : PackageCase :=
  demo id text (suspensionBranches ("Sorge des bezeichneten Elternteils · " ++ f.scope.description) f t) t

private def otherParentCase (id text : String) (f : OtherParentFacts) (t : Tick := 16) : PackageCase :=
  demo id text (otherParentBranches ("Sorgeausübung des anderen Elternteils · " ++ f.scope.description) f t) t

private def lossCase (id text : String) (f : CustodyLossFacts) (t : Tick := 20) : PackageCase :=
  demo id text (custodyLossBranches ("Status der Sorge rund um den betroffenen Elternteil · " ++ f.scope.description) f t) t

private def stayCase (id text : String) (f : StayFacts) (t : Tick := 20) : PackageCase :=
  demo id text (householdStayBranches "Aufenthalt des Kindes K bei der konkret bezeichneten Bezugsperson" f t) t

def package : Package := {
  id := "custody-during-separation", title := "Sorge bei Trennung, Ruhen, Tod und Verbleib nach §§ 1671–1682 BGB", cases := [
    separationCase "TRENN-JOINT-CONSENT" "Bei fortdauernder Trennung stimmt der andere gemeinsam sorgeberechtigte Elternteil der Alleinsorge zu. Ein rechtserheblicher Kindeswiderspruch liegt nicht vor." jointConsensual,
    separationCase "TRENN-JOINT-AGE-FOURTEEN" "Genau mit vollendetem vierzehnten Lebensjahr widerspricht das Kind der Übertragung." oppositionAtFourteen,
    separationCase "TRENN-JOINT-AGE-THIRTEEN" "Das dreizehnjährige Kind widerspricht der Übertragung. Die besondere Altersgrenze ist noch nicht erreicht." oppositionBeforeFourteen,
    separationCase "TRENN-JOINT-AGE-OPEN" "Das Kind widerspricht. Ob es den maßgeblichen Altersgrenzpunkt erreicht hat, bleibt offen."
      { oppositionAtFourteen with childAtLeastFourteenAtReferenceTime := .unknown },
    separationCase "TRENN-JOINT-BEST-WELFARE" "Der Zustimmungsweg ist gesperrt. Aufhebung der gemeinsamen Sorge und Übertragung entsprechen dennoch nach festgestellter Prognose dem Kindeswohl am besten." bestDespiteOpposition,
    separationCase "TRENN-JOINT-DIFFERENT-STATUTE" "Die beste Kindeswohllösung ist fachlich belegt. Eine andere Vorschrift ordnet die Sorge für diesen Bereich zwingend abweichend zu."
      { bestDespiteOpposition with otherStatutoryArrangementRequired := .yes, soleCustodyTransferOrder := noScopeEvent },
    separationCase "TRENN-JOINT-TEMPORARY-SEPARATION" "Gemeinsam sorgeberechtigte Eltern leben lediglich vorübergehend getrennt."
      { jointConsensual with liveApartNotMerelyTemporary := .no, soleCustodyTransferOrder := noScopeEvent },
    separationCase "TRENN-JOINT-ORDER-EFFECTIVE" "Der gerichtliche Beschluss zur Übertragung der beantragten Personensorge ist eingetreten." jointConsensual 18,
    separationCase "TRENN-MATERNAL-CONSENT" "Die bisher allein sorgeberechtigte Mutter stimmt zu. Kindeswohl und Kindeswiderspruch stehen dem Antrag des Vaters nicht entgegen." fatherAndMotherConsent,
    separationCase "TRENN-MATERNAL-WELFARE-CONTRARY" "Die Mutter stimmt zu, die Übertragung widerspricht dem Kindeswohl jedoch ausdrücklich." paternalConsentContrary,
    separationCase "TRENN-PATERNAL-BEST-WELFARE" "Gemeinsame Sorge kommt nicht in Betracht. Alleinsorge des Vaters entspricht dem Kindeswohl am besten." fatherBestSolution,
    separationCase "TRENN-PATERNAL-JOINT-AVAILABLE" "Gemeinsame Sorge kommt weiterhin in Betracht."
      { fatherBestSolution with jointCustodyAvailable := .yes },
    separationCase "TRENN-ADOPTION-FICTION" "Sorge der Mutter ruht aufgrund § 1751 Absatz 1 Satz 1. Der Vater beantragte gemeinsame Sorge. Die Übertragung widerspricht dem Kindeswohl nicht." adoptionWithJointPetition,
    separationCase "TRENN-ADOPTION-WELFARE-OPEN" "Die Antragsfiktion ist belegt, die Kindeswohlprüfung ist noch offen."
      { adoptionWithJointPetition with transferContraryToChildWelfare := .unknown },
    suspensionCase "TRENN-SUSPENSION-INCAPABLE" "Geschäftsunfähigkeit des Elternteils ist für den Bezugszeitpunkt festgestellt." legalIncapacity,
    suspensionCase "TRENN-SUSPENSION-MINOR-GUARDIAN" "Der minderjährige Elternteil ist beschränkt geschäftsfähig und übt Personensorge neben dem Vormund aus. Beide sind uneinig." limitedMinor,
    suspensionCase "TRENN-SUSPENSION-MINOR-PROPERTY" "Weil Vermögenssorge und Vertretung im Vordergrund stehen, greift die Sonderregel für Personensorge nicht."
      { limitedMinor with scope := .property },
    suspensionCase "TRENN-SUSPENSION-MINOR-OTHER-PARENT" "Der andere Elternteil ist gesetzlicher Vertreter und uneinig mit dem beschränkt geschäftsfähigen Elternteil. Die gesetzlich bedeutsame Einzelfrage ist abgegrenzt."
      { limitedMinor with statutoryRepresentative := .otherParent },
    suspensionCase "TRENN-FACTUAL-NO-ORDER" "Der Elternteil ist tatsächlich verhindert. Ein gerichtlicher Ruhensbeschluss liegt ausdrücklich nicht vor." ordinaryInability,
    suspensionCase "TRENN-FACTUAL-ORDER-NOT-YET" "Gerichtliche Feststellung der länger dauernden Nichtausübbarkeit wird erst nach dem Bezugszeitpunkt wirksam." factualOrderAndLaterRevival 9,
    suspensionCase "TRENN-FACTUAL-STILL-PAUSED" "Der tatsächliche Hindernisgrund ist inzwischen weggefallen. Die gerichtliche Feststellung seines Wegfalls liegt noch nicht vor." factualOrderAndLaterRevival 18,
    suspensionCase "TRENN-FACTUAL-REVIVAL" "Gerichtliche Feststellung über den Wegfall des tatsächlichen Hindernisses ist wirksam. Weitere Gründe liegen nicht vor." factualOrderAndLaterRevival 20,
    suspensionCase "TRENN-FACTUAL-REVIVAL-OTHER-CAUSE" "Ein tatsächlicher Ruhensgrund wird beseitigt. Unabhängig davon ist der Elternteil weiterhin geschäftsunfähig."
      { factualOrderAndLaterRevival with parentCapacityNow := .incapable } 20,
    suspensionCase "TRENN-CONFIDENTIAL-BIRTH-PAUSE" "Die Geburt ist rechtlich als vertrauliche Geburt eingeordnet. Ein Gericht hat die erforderliche spätere Erklärung noch nicht festgestellt." confBirth 15,
    suspensionCase "TRENN-CONFIDENTIAL-BIRTH-REVIVAL" "Das Familiengericht hat festgestellt, dass ein Elternteil ihm gegenüber die erforderlichen Angaben für den Geburtseintrag gemacht hat." confBirth 16,
    otherParentCase "TRENN-OTHER-PARENT-FACTUAL" "Gemeinsame Sorge besteht. Ein Elternteil ist tatsächlich verhindert. Ein Gericht hat kein Ruhen festgestellt." jointTemporaryInability,
    otherParentCase "TRENN-OTHER-PARENT-LIMITED-SHARING" "Beschränkte Geschäftsfähigkeit begründet Ruhen, aber im Personensorgebereich verbleibt die Mitbefugnis neben dem Vertreter."
      { jointTemporaryInability with preventedParent := limitedMinor },
    otherParentCase "TRENN-OTHER-PARENT-LIMITED-FACTUAL" "Grundsätzlich verbleibt dem beschränkt geschäftsfähigen Elternteil Personensorge. Tatsächlich ist er in dieser Angelegenheit verhindert."
      { jointTemporaryInability with preventedParent := { limitedMinor with actualInabilityToExerciseNow := .yes } },
    otherParentCase "TRENN-OTHER-PARENT-SOLE-EXCEPTION" "Die nur vorübergehend verhinderte Mutter war nach § 1626a Absatz 3 allein sorgeberechtigt." soleTemporaryInability,
    otherParentCase "TRENN-OTHER-PARENT-DURABLE-PAUSE" "Alleinsorge nach § 1671 ruht gerichtlich festgestellt. Ein Wegfall ist nicht zu erwarten. Der Sorgewechsel widerspricht dem Kindeswohl nicht." prolongedSoleSuspension,
    otherParentCase "TRENN-OTHER-PARENT-RECOVERY-PROSPECT" "Die Alleinsorge ruht, aber es besteht Aussicht auf Wegfall des Ruhensgrundes."
      { prolongedSoleSuspension with noProspectSuspensionWillEnd := .no, transferToOtherParentOrder := noScopeEvent },
    otherParentCase "TRENN-OTHER-PARENT-DURABLE-ORDER" "Der Beschluss zur Übertragung auf den anderen Elternteil ist für diese Sorge wirksam geworden." prolongedSoleSuspension 23,
    otherParentCase "TRENN-OTHER-PARENT-NOT-ABLE" "Die alleinige Ausübung scheitert an fehlender rechtlicher Ausübungsbefugnis des anderen Elternteils."
      { jointTemporaryInability with otherParentHasLegalExerciseCapacity := .no },
    lossCase "TRENN-DEATH-JOINT-PRIOR" "Beim festgestellten tatsächlichen Tod bestand gemeinsame Sorge. Der andere rechtliche Elternteil lebt." actualParentsDeath,
    lossCase "TRENN-DEATH-SOLE-PRIOR" "Der verstorbene Elternteil hatte die Sorge nach § 1671 allein. Kindeswohl widerspricht nicht. Der Übertragungsbeschluss liegt am Bezugszeitpunkt noch nicht vor." actualSoleDeath 18,
    lossCase "TRENN-DEATH-SOLE-ORDER" "Der gerichtliche Übertragungsbeschluss auf den überlebenden Elternteil ist wirksam." actualSoleDeath 19,
    lossCase "TRENN-DEATH-SOLE-CHILD-WELFARE" "Die Übertragung auf den überlebenden Elternteil widerspricht nach Beurteilung dem Wohl des Kindes."
      { actualSoleDeath with transferContraryToChildWelfare := .yes, transferToRemainingParentOrder := noScopeEvent },
    lossCase "TRENN-WITHDRAWAL-SCOPE" "Gericht entzieht einem Elternteil einen konkret zugeordneten Bereich gemeinsamer Vermögenssorge." withdrawnProperty,
    lossCase "TRENN-WITHDRAWAL-OUTSIDE" "Die Sorgeentziehung betrifft ausschließlich Vermögenssorge. Geprüft wird das Aufenthaltsbestimmungsrecht."
      { withdrawnProperty with
        scope := .residenceDetermination,
        custodyWithdrawn := { withdrawnProperty.custodyWithdrawn with coversConsideredScope := .no } },
    lossCase "TRENN-WITHDRAWAL-SOLE-PRIOR" "Bei wirksamer gerichtlicher Entziehung bestand vorher Alleinsorge nach § 1671. Eine Übertragung widerspricht dem Kindeswohl nicht."
      { withdrawnProperty with priorSorge := .soleTransfer1671 },
    lossCase "TRENN-DECLARED-DEATH-ORDER-PENDING" "Der angenommene Todeszeitpunkt liegt in der Vergangenheit. Der gerichtliche Beschluss ist noch nicht wirksam." declaredJointDeath 10,
    lossCase "TRENN-DECLARED-DEATH-JOINT" "Todeserklärung ist wirksam. Für den maßgeblichen Todeszeitpunkt bestand gemeinsame Sorge." declaredJointDeath 17,
    lossCase "TRENN-DECLARED-DEATH-DETERMINED" "Gericht hat die Todeszeit nach Verschollenheitsgesetz festgestellt. Die betreffende Sorge bestand zuvor allein nach § 1626a Absatz 3."
      { declaredSoleDeath with declaredDeath := { proposedDeath with kind := .judiciallyDeterminedDeathTime } } 17,
    lossCase "TRENN-DECLARED-DEATH-INCONSISTENT" "Der vorgegebene Todeszeitpunkt liegt nach der bereits wirksamen gerichtlichen Feststellung."
      { declaredJointDeath with declaredDeath := { proposedDeath with legalDeathAt := some 19 } } 20,
    lossCase "TRENN-RETURNING-PARENT-APPLICATION" "Der für tot erklärte Elternteil lebt noch und stellt einen Antrag. Die frühere Sachzuständigkeit ist belegt." presumedDeceasedStillAlive 20,
    lossCase "TRENN-RETURNING-PARENT-ORDER" "Die gerichtliche Rückübertragung der Sorge auf den lebenden Elternteil wird wirksam." presumedDeceasedStillAlive 23,
    stayCase "TRENN-STAY-SPOUSE" "Kind lebte länger mit seinem Elternteil und dessen Ehegatten. Der nun nach § 1680 allein aufenthaltsbestimmungsberechtigte andere Elternteil will das Kind wegnehmen. Kindeswohlgefährdung ist belegt." spouseStay,
    stayCase "TRENN-STAY-PARTNER" "Betroffene Bezugsperson ist der Lebenspartner des Elternteils, bei dem das Kind länger lebte." lifePartnerStay,
    stayCase "TRENN-STAY-ADULT-CONTACT" "Betroffene volljährige Bezugsperson hat ein rechtlich festgestelltes Umgangsrecht nach § 1685 Absatz 1." otherAdultStay,
    stayCase "TRENN-STAY-NO-CONTACT-RIGHT" "Die volljährige Bezugsperson hat das bezeichnete Umgangsrecht ausdrücklich nicht."
      { otherAdultStay with legalAdultContactEntitlement1685One := .no, stayOrder := noScopeEvent },
    stayCase "TRENN-STAY-NO-RESIDENCE-SCOPE" "Der betreffende Elternteil erhielt über die gerichtliche Sorgeentziehung ausschließlich Vermögenssorge."
      { spouseStay with authoritySource := .from1680 withdrawnProperty, stayOrder := noScopeEvent },
    stayCase "TRENN-STAY-WELFARE-CLEARED" "Nach einer ergangenen Anordnung gefährdet die Wegnahme das Kindeswohl inzwischen ausdrücklich nicht mehr."
      { spouseStay with removingWouldEndangerChildNow := .no }] }

end GermanLegalLean.BGB.CustodyDuringSeparation
