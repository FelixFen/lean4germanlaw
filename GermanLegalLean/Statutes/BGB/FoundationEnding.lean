import GermanLegalLean.Statutes.BGB.FoundationConstitutionAndCapital

namespace GermanLegalLean.BGB.FoundationEnding

open PerformanceBreach (Occurrence Record)

abbrev finalFailureSource := "bgb.87.1.1.soll-dissolution-for-final-purpose-failure"
abbrev possibleAmendmentSource := "bgb.87.1.2.charter-amendment-avoids-final-failure"
abbrev differentOrganSource := "bgb.87.1.3.another-organ-by-charter"
abbrev expiredConsumptionSource := "bgb.87.2.1.must-dissolve-expired-consumption-foundation"
abbrev approvalSource := "bgb.87.3.1.approved-organ-dissolution"
abbrev subsidiarySource := "bgb.87a.1.1.subsidiary-soll-annulment"
abbrev annulExpiredSource := "bgb.87a.2.1.1.required-annulment-after-expiry"
abbrev annulDangerSource := "bgb.87a.2.1.2.required-annulment-for-unavoidable-danger"
abbrev annulForeignSource := "bgb.87a.2.1.3.required-annulment-for-administration-abroad"
abbrev insolvencyOpenedSource := "bgb.87b.1.insolvency-opened"
abbrev insolvencyDeniedSource := "bgb.87b.1.final-refusal-for-insufficient-assets"

inductive CompetentOrgan
  | board
  | other (namedInCharter : Evidence)
  | outsider
  | unknown
  deriving Repr

structure Grounds where
  foundationBeforeEnding : FoundationConstitutionAndCapital.Situation
  assessmentTime : Tick
  purposeNoLongerFeasible : Evidence := .unknown
  canRestorePurposeWithCharterAmendment : Evidence := .unknown
  consumptionTermEnded : Record Occurrence := {}
  termEndBelongsToThisFoundation : Evidence := .unknown
  foundationThreatensPublicGood : Evidence := .unknown
  threatCanBeAvertedByAnotherMeasure : Evidence := .unknown
  administrativeSeatAbroad : Evidence := .unknown
  authorityCanRestoreDomesticSeatInReasonableTime : Evidence := .unknown
  deriving Repr

def Grounds.identified (f : Grounds) (sources : List String) : Guard :=
  f.foundationBeforeEnding.active sources

def Grounds.possibleAmendment (f : Grounds) : Guard :=
  .fact "Eine zulässige Satzungsänderung erlaubt wieder dauernde und nachhaltige Zweckerfüllung"
    f.canRestorePurposeWithCharterAmendment [possibleAmendmentSource]

def Grounds.finalFailure (f : Grounds) : Guard := .all [
  f.identified [finalFailureSource],
  .fact "Die Stiftung kann ihren bestehenden Zweck nicht mehr dauernd und nachhaltig erfüllen"
    f.purposeNoLongerFeasible [finalFailureSource],
  .deny f.possibleAmendment]

def Grounds.expiredConsumption (f : Grounds) (time : Tick) : Guard := .all [
  f.identified [expiredConsumptionSource], f.foundationBeforeEnding.consumption,
  f.consumptionTermEnded.guard "Ablauf der rechtswirksam bestimmten Dauer dieser Verbrauchsstiftung"
    [expiredConsumptionSource] fun event => .all [
      event.observed time "Maßgebliches Ende der Errichtungszeit" [expiredConsumptionSource],
      .fact "Fristende gehört zu genau dieser Verbrauchsstiftung" f.termEndBelongsToThisFoundation
        [expiredConsumptionSource]]]

def Grounds.dangerGround (f : Grounds) : Guard := .all [
  f.identified [annulDangerSource],
  .fact "Die Stiftung gefährdet das Gemeinwohl" f.foundationThreatensPublicGood [annulDangerSource],
  .deny (.fact "Die festgestellte Gefahr kann auf andere Weise beseitigt werden"
    f.threatCanBeAvertedByAnotherMeasure [annulDangerSource])]

def Grounds.foreignGround (f : Grounds) : Guard := .all [
  f.identified [annulForeignSource],
  .fact "Der tatsächliche Verwaltungssitz wurde im Ausland begründet" f.administrativeSeatAbroad [annulForeignSource],
  .deny (.fact "Die Behörde kann die Rückverlegung ins Inland in angemessener Zeit erreichen"
    f.authorityCanRestoreDomesticSeatInReasonableTime [annulForeignSource])]

structure OrganDissolution where
  grounds : Grounds
  organ : CompetentOrgan
  competenceShiftedByCharter : Evidence := .unknown
  dissolutionResolution : Record Occurrence := {}
  resolutionIdentifiesThisDissolution : Evidence := .unknown
  resolutionLegallyAdopted : Evidence := .unknown
  approvingAuthorityCompetent : Evidence := .unknown
  approval : Record Occurrence := {}
  approvalIdentifiesThisResolution : Evidence := .unknown
  approvalIsLegallyEffective : Evidence := .unknown
  deriving Repr

def OrganDissolution.competence (f : OrganDissolution) : Guard :=
  match f.organ with
  | .board => .deny (.fact "Satzung weist die Auflösungsentscheidung wirksam einem anderen Organ zu"
    f.competenceShiftedByCharter [differentOrganSource])
  | .other named => .fact "Satzung weist die Auflösungsentscheidung wirksam genau diesem anderen Organ zu"
    named [differentOrganSource]
  | .outsider => .bottom
  | .unknown => .fact "Zuständiges Stiftungsorgan für Auflösung geklärt" .unknown [differentOrganSource]

def OrganDissolution.resolvedAt (f : OrganDissolution) (time : Tick) : Guard := .all [
  f.competence,
  f.dissolutionResolution.guard "Wirksamer Auflösungsbeschluss dieses Organs"
    [approvalSource] fun event => .all [
      event.observed time "Organ hat die bezeichnete Auflösung beschlossen" [approvalSource],
      .fact "Beschluss betrifft genau die bezeichnete Stiftung und Auflösung"
        f.resolutionIdentifiesThisDissolution [approvalSource],
      .fact "Organbeschluss ist nach den sonst anwendbaren Verfahrensregeln wirksam"
        f.resolutionLegallyAdopted [approvalSource]]]

def organRules (f : OrganDissolution) : List (Branch String) :=
  let g := f.grounds
  let name := g.foundationBeforeEnding.foundation
  let now := g.assessmentTime
  [⟨"available-charter-amendment-prevents-finding-final-failure", [possibleAmendmentSource], name,
    "Die noch mögliche wirksame Satzungsänderung schließt die endgültige Zweckverfehlung in diesem Prüfpfad aus.",
    .all [g.identified [possibleAmendmentSource], g.possibleAmendment], none⟩,
   ⟨"charter-may-assign-organ-responsible-for-dissolution", [differentOrganSource], name,
    "Die Stiftungssatzung kann einem anderen Organ die Entscheidung über die Auflösung übertragen.",
    g.identified [differentOrganSource], none⟩,
   ⟨"competent-organ-should-dissolve-for-final-purpose-failure", [finalFailureSource, possibleAmendmentSource, differentOrganSource],
    name, "Das zuständige Organ soll die Stiftung wegen endgültig nicht mehr möglicher Zweckerfüllung auflösen.",
    .all [g.finalFailure, f.competence], none⟩,
   ⟨"expired-consumption-foundation-must-be-dissolved", [expiredConsumptionSource], name,
    "Die Verbrauchsstiftung ist nach Ablauf der Errichtungszeit aufzulösen.",
    g.expiredConsumption now, g.consumptionTermEnded.selected.map (·.atTime)⟩,
   ⟨"organ-dissolution-needs-authority-approval", [approvalSource], name,
    "Die beschlossene Auflösung durch das Stiftungsorgan bedarf rechtlich der behördlichen Genehmigung.",
    .all [g.identified [approvalSource], f.resolvedAt now], f.dissolutionResolution.selected.map (·.atTime)⟩,
   ⟨"dissolution-by-organ-effective-with-approval", [approvalSource], name,
    "Die Auflösung durch das Stiftungsorgan ist wirksam genehmigt.",
    .all [g.identified [approvalSource],
      .fact "Genehmigung erteilt die nach Landesrecht zuständige Behörde"
        f.approvingAuthorityCompetent [approvalSource],
      f.approval.guard "Wirksame behördliche Genehmigung dieses Beschlusses" [approvalSource] fun event => .all [
        event.observed now "Genehmigung der Organauflösung" [approvalSource],
        .fact "Behördliche Genehmigung erfasst diesen Auflösungsbeschluss" f.approvalIdentifiesThisResolution [approvalSource],
        .fact "Behördliche Genehmigung ist rechtlich wirksam" f.approvalIsLegallyEffective [approvalSource],
        f.resolvedAt event.atTime]], f.approval.selected.map (·.atTime)⟩]

structure AuthorityAnnulment where
  grounds : Grounds
  competentAuthority : Evidence := .unknown
  interventionNeededBecauseOrganDidNotAct : Evidence := .unknown
  timelyDecisionOfOrgan : Evidence := .unknown
  decisionWithoutUndueDelay : Evidence := .unknown
  annulment : Record Occurrence := {}
  annulmentCoversThisFoundation : Evidence := .unknown
  legallyEffectiveAnnulment : Evidence := .unknown
  deriving Repr

def AuthorityAnnulment.subsidiary (f : AuthorityAnnulment) : Guard := .all [
  f.grounds.finalFailure,
  .fact "Eingreifen der zuständigen Behörde ist wegen fehlender Organentscheidung erforderlich"
    f.interventionNeededBecauseOrganDidNotAct [subsidiarySource],
  .deny (.fact "Zuständiges Organ hat rechtzeitig über die Auflösung entschieden"
    f.timelyDecisionOfOrgan [subsidiarySource])]

def AuthorityAnnulment.expiryGroundAt (f : AuthorityAnnulment) (time : Tick) : Guard := .all [
  f.grounds.expiredConsumption time,
  .fact "Behördliches Eingreifen ist wegen fehlender unverzüglicher Organentscheidung erforderlich"
    f.interventionNeededBecauseOrganDidNotAct [annulExpiredSource],
  .deny (.fact "Zuständiges Organ hat unverzüglich über die Auflösung entschieden"
    f.decisionWithoutUndueDelay [annulExpiredSource])]

def annulmentRules (f : AuthorityAnnulment) : List (Branch String) :=
  let g := f.grounds
  let now := g.assessmentTime
  let name := g.foundationBeforeEnding.foundation
  let authority := Guard.fact "Für diesen Vorgang nach Landesrecht zuständige Behörde identifiziert"
    f.competentAuthority [subsidiarySource, annulExpiredSource, annulDangerSource, annulForeignSource]
  [⟨"authority-should-annul-if-organ-did-not-act-in-time", [subsidiarySource], name,
    "Die zuständige Behörde soll die Stiftung bei endgültiger Zweckverfehlung und erforderlichem Eingreifen aufheben.",
    .all [authority, f.subsidiary], none⟩,
   ⟨"authority-must-annul-expired-consumption-foundation", [annulExpiredSource], name,
    "Die zuständige Behörde muss wegen Ablaufs der Verbrauchszeit und unterbliebener unverzüglicher Organentscheidung eingreifen.",
    .all [authority, f.expiryGroundAt now], none⟩,
   ⟨"authority-must-annul-for-unavoidable-public-danger", [annulDangerSource], name,
    "Die zuständige Behörde muss die Stiftung wegen der auf andere Weise nicht abwendbaren Gemeinwohlgefährdung aufheben.",
    .all [authority, g.dangerGround], none⟩,
   ⟨"authority-must-annul-for-irremediable-foreign-management", [annulForeignSource], name,
    "Die zuständige Behörde muss die Stiftung wegen des nicht rechtzeitig ins Inland zurückführbaren Verwaltungssitzes aufheben.",
    .all [authority, g.foreignGround], none⟩,
   ⟨"authority-has-effectively-annulled-foundation", [subsidiarySource, annulExpiredSource, annulDangerSource, annulForeignSource], name,
    "Die zuständige Behörde hat die Stiftung im bezeichneten gesetzlichen Aufhebungsweg wirksam aufgehoben.",
    .all [authority, f.annulment.guard "Tatsächlich wirksame behördliche Aufhebung" [subsidiarySource] fun event =>
      .all [event.observed now "Rechtlich wirksame Aufhebung" [subsidiarySource],
        .fact "Aufhebung betrifft die bezeichnete Stiftung" f.annulmentCoversThisFoundation [subsidiarySource],
        .fact "Aufhebungsakt ist nach den einschlägigen Vorschriften wirksam"
          f.legallyEffectiveAnnulment [subsidiarySource]]],
    f.annulment.selected.map (·.atTime)⟩]

structure InsolvencyDismissal where
  refusal : Occurrence
  insufficientAssets : Evidence := .unknown
  pertainsToThisFoundation : Evidence := .unknown
  finality : Record Occurrence := {}
  sameOrderBecameFinal : Evidence := .unknown
  deriving Repr

structure InsolvencyCase where
  grounds : Grounds
  opening : Record Occurrence := {}
  openingEffectiveForThisFoundation : Evidence := .unknown
  dismissal : Record InsolvencyDismissal := {}
  deriving Repr

def insolvencyRules (f : InsolvencyCase) : List (Branch String) :=
  let name := f.grounds.foundationBeforeEnding.foundation
  let time := f.grounds.assessmentTime
  [⟨"foundation-dissolved-when-insolvency-proceeding-opens", [insolvencyOpenedSource], name,
    "Die wirksame Insolvenzeröffnung löst die Stiftung auf.",
    .all [f.grounds.identified [insolvencyOpenedSource],
      f.opening.guard "Insolvenzeröffnung gerade für diese Stiftung" [insolvencyOpenedSource] fun event => .all [
        event.observed time "Eröffnung" [insolvencyOpenedSource],
        .fact "Eröffnungsentscheidung ist für diese Stiftung rechtlich wirksam"
          f.openingEffectiveForThisFoundation [insolvencyOpenedSource]]], f.opening.selected.map (·.atTime)⟩,
   ⟨"foundation-dissolved-on-final-insufficient-assets-refusal", [insolvencyDeniedSource], name,
    "Die Stiftung ist mit Rechtskraft der Abweisung des Insolvenzantrags mangels Masse aufgelöst.",
    .all [f.grounds.identified [insolvencyDeniedSource],
      f.dismissal.guard "Abweisungsbeschluss mangels Masse" [insolvencyDeniedSource] fun dismissal => .all [
        dismissal.refusal.observed time "Beschluss über die Eröffnung" [insolvencyDeniedSource],
        .fact "Verfahrensbeschluss betrifft die bezeichnete Stiftung" dismissal.pertainsToThisFoundation [insolvencyDeniedSource],
        .fact "Eröffnung mangels Masse abgewiesen" dismissal.insufficientAssets [insolvencyDeniedSource],
        dismissal.finality.guard "Rechtskraft desselben Beschlusses" [insolvencyDeniedSource] fun event => .all [
          event.observed time "Rechtskraft" [insolvencyDeniedSource],
          .fact "Rechtskraft betrifft denselben Abweisungsbeschluss"
            dismissal.sameOrderBecameFinal [insolvencyDeniedSource],
          .check "Rechtskraft liegt nicht vor dem Abweisungsbeschluss" (dismissal.refusal.atTime ≤ event.atTime)]]],
    f.dismissal.selected.bind (fun dismissal => dismissal.finality.selected.map (·.atTime))⟩]

private def happened (name : String) (atTime : Tick) : Occurrence := ⟨name, atTime, .yes⟩

private def only (entry : α) : Record α := ⟨some entry, .yes⟩

private def absent : Record α := ⟨none, .yes⟩

def failing : Grounds := {
  foundationBeforeEnding := FoundationConstitutionAndCapital.existing, assessmentTime := 24,
  purposeNoLongerFeasible := .yes, canRestorePurposeWithCharterAmendment := .no, consumptionTermEnded := absent,
  foundationThreatensPublicGood := .no, administrativeSeatAbroad := .no }

def expired : Grounds := {
  failing with
  foundationBeforeEnding := { failing.foundationBeforeEnding with duration := .consumption },
  consumptionTermEnded := only (happened "Satzungsmäßiges Zeitende" 10),
  termEndBelongsToThisFoundation := .yes }

def board : OrganDissolution := {
  grounds := failing, organ := .board, competenceShiftedByCharter := .no,
  dissolutionResolution := only (happened "Zugeordneter wirksamer Auflösungsbeschluss" 12),
  resolutionIdentifiesThisDissolution := .yes, resolutionLegallyAdopted := .yes,
  approvingAuthorityCompetent := .yes, approval := absent, approvalIdentifiesThisResolution := .yes,
  approvalIsLegallyEffective := .yes }

def approved : OrganDissolution := {
  board with approval := only (happened "Zugeordnete wirksame Genehmigung" 19) }

def authority : AuthorityAnnulment := {
  grounds := failing, competentAuthority := .yes,
  interventionNeededBecauseOrganDidNotAct := .yes, timelyDecisionOfOrgan := .no,
  decisionWithoutUndueDelay := .no, annulment := absent }

def approvedAnnulment : AuthorityAnnulment := {
  authority with
  annulment := only (happened "Wirksame behördliche Aufhebung der Stiftung" 20),
  annulmentCoversThisFoundation := .yes, legallyEffectiveAnnulment := .yes }

def opening : InsolvencyCase := {
  grounds := failing, opening := only (happened "Wirksame Eröffnung für diese Stiftung" 13),
  openingEffectiveForThisFoundation := .yes, dismissal := absent }

def refusal : InsolvencyDismissal := {
  refusal := happened "Abweisung mangels Masse" 11, insufficientAssets := .yes, pertainsToThisFoundation := .yes,
  finality := only (happened "Rechtskraft desselben Beschlusses" 18), sameOrderBecameFinal := .yes }

def dismissed : InsolvencyCase :=
  { opening with opening := absent, dismissal := only refusal }

private def status (branches : List (Branch String)) (key : String) : Option Evidence :=
  (branches.find? fun branch => branch.id == key).map fun branch =>
    if branch.supported then .yes else if branch.guard.established false then .no else .unknown

private def onsetOf (branches : List (Branch String)) (key : String) : Option Tick :=
  (branches.find? fun branch => branch.id == key && branch.supported).bind (·.eventAt)

theorem finalPurposeFailureRequiresExcludingAnAvailableAmendment :
    status (organRules board) "competent-organ-should-dissolve-for-final-purpose-failure" = some .yes ∧
    status (organRules { board with grounds := { failing with canRestorePurposeWithCharterAmendment := .yes } })
      "available-charter-amendment-prevents-finding-final-failure" = some .yes ∧
    status (organRules { board with grounds := { failing with canRestorePurposeWithCharterAmendment := .yes } })
      "competent-organ-should-dissolve-for-final-purpose-failure" = some .no ∧
    status (organRules { board with grounds := { failing with canRestorePurposeWithCharterAmendment := .unknown } })
      "competent-organ-should-dissolve-for-final-purpose-failure" = some .unknown ∧
    status (organRules { board with competenceShiftedByCharter := .yes })
      "competent-organ-should-dissolve-for-final-purpose-failure" = some .no ∧
    status (organRules { board with organ := .other .yes })
      "competent-organ-should-dissolve-for-final-purpose-failure" = some .yes := by decide

theorem expiryAndValidOrganApprovalHaveSeparateTimes :
    onsetOf (organRules { board with grounds := expired }) "expired-consumption-foundation-must-be-dissolved" = some 10 ∧
    status (organRules { board with grounds := expired }) "dissolution-by-organ-effective-with-approval" = some .no ∧
    status (organRules { board with grounds := { expired with assessmentTime := 9 } })
      "expired-consumption-foundation-must-be-dissolved" = some .no ∧
    status (organRules board) "organ-dissolution-needs-authority-approval" = some .yes ∧
    onsetOf (organRules approved) "dissolution-by-organ-effective-with-approval" = some 19 ∧
    status (organRules { approved with resolutionLegallyAdopted := .unknown })
      "dissolution-by-organ-effective-with-approval" = some .unknown ∧
    status (organRules { approved with approval := only (happened "Genehmigung ohne vorliegenden Beschluss" 8) })
      "dissolution-by-organ-effective-with-approval" = some .no := by decide

theorem annulmentForFailureAndExpiryRequiresSpecificOrganInaction :
    status (annulmentRules authority) "authority-should-annul-if-organ-did-not-act-in-time" = some .yes ∧
    status (annulmentRules { authority with timelyDecisionOfOrgan := .yes })
      "authority-should-annul-if-organ-did-not-act-in-time" = some .no ∧
    status (annulmentRules { authority with timelyDecisionOfOrgan := .unknown })
      "authority-should-annul-if-organ-did-not-act-in-time" = some .unknown ∧
    status (annulmentRules { authority with grounds := expired }) "authority-must-annul-expired-consumption-foundation" =
      some .yes ∧
    status (annulmentRules { authority with grounds := expired, decisionWithoutUndueDelay := .yes })
      "authority-must-annul-expired-consumption-foundation" = some .no ∧
    onsetOf (annulmentRules approvedAnnulment) "authority-has-effectively-annulled-foundation" = some 20 ∧
    status (annulmentRules authority) "authority-has-effectively-annulled-foundation" = some .no := by decide

theorem unavoidableRiskAndForeignManagementAreIndependentGrounds :
    status (annulmentRules { authority with grounds := { failing with
      foundationThreatensPublicGood := .yes, threatCanBeAvertedByAnotherMeasure := .no } })
      "authority-must-annul-for-unavoidable-public-danger" = some .yes ∧
    status (annulmentRules { authority with grounds := { failing with
      foundationThreatensPublicGood := .yes, threatCanBeAvertedByAnotherMeasure := .yes } })
      "authority-must-annul-for-unavoidable-public-danger" = some .no ∧
    status (annulmentRules { authority with grounds := { failing with
      administrativeSeatAbroad := .yes, authorityCanRestoreDomesticSeatInReasonableTime := .no } })
      "authority-must-annul-for-irremediable-foreign-management" = some .yes ∧
    status (annulmentRules { authority with grounds := { failing with administrativeSeatAbroad := .yes } })
      "authority-must-annul-for-irremediable-foreign-management" = some .unknown := by decide

theorem insolvencyOpeningAndFinalInsufficientAssetsRefusalAreDifferentEvents :
    onsetOf (insolvencyRules opening) "foundation-dissolved-when-insolvency-proceeding-opens" = some 13 ∧
    onsetOf (insolvencyRules dismissed) "foundation-dissolved-on-final-insufficient-assets-refusal" = some 18 ∧
    status (insolvencyRules { dismissed with grounds := { failing with assessmentTime := 17 } })
      "foundation-dissolved-on-final-insufficient-assets-refusal" = some .no ∧
    status (insolvencyRules { dismissed with dismissal := only { refusal with insufficientAssets := .no } })
      "foundation-dissolved-on-final-insufficient-assets-refusal" = some .no ∧
    status (insolvencyRules { dismissed with dismissal := only { refusal with sameOrderBecameFinal := .no } })
      "foundation-dissolved-on-final-insufficient-assets-refusal" = some .no := by decide

private def sample (id description : String) (branches : List (Branch String)) (time : Tick := 24) : PackageCase :=
  ⟨id, description, branches, some time, [], []⟩

def cases : List PackageCase := [
  sample "fe-purpose-failure" "Der bisherige Zweck kann endgültig nicht mehr nachhaltig und dauerhaft erfüllt werden."
    (organRules board),
  sample "fe-amendment-available" "Eine zulässige Satzungsänderung erlaubt die Fortführung des Stiftungszwecks."
    (organRules { board with grounds := { failing with canRestorePurposeWithCharterAmendment := .yes } }),
  sample "fe-amendment-open" "Die Möglichkeit eines zulässigen Änderungswegs ist ungeprüft."
    (organRules { board with grounds := { failing with canRestorePurposeWithCharterAmendment := .unknown } }),
  sample "fe-shifted-organ" "Die Satzung bestimmt ein anderes zuständiges Organ für die Auflösung."
    (organRules { board with organ := .other .yes, competenceShiftedByCharter := .yes }),
  sample "fe-consumption-expired" "Die wirksam bestimmte Zeit der Verbrauchsstiftung ist bei t=10 abgelaufen."
    (organRules { board with grounds := expired }),
  sample "fe-consumption-not-expired" "Die Bewertung bei t=9 liegt vor dem Ende der Errichtungszeit."
    (organRules { board with grounds := { expired with assessmentTime := 9 } }) 9,
  sample "fe-approved" "Ein wirksam gefasster Beschluss bei t=12 wird bei t=19 rechtswirksam genehmigt."
    (organRules approved),
  sample "fe-approval-wrong-order" "Die Genehmigung betrifft eine andere Beschlussfassung."
    (organRules { approved with approvalIdentifiesThisResolution := .no }),
  sample "fe-authority-subsidiary" "Zuständiges Organ entscheidet nicht rechtzeitig. Das gesetzliche Eingreifen der Behörde ist notwendig."
    (annulmentRules authority),
  sample "fe-authority-open" "Der Aktenbefund über rechtzeitiges Handeln des zuständigen Organs fehlt."
    (annulmentRules { authority with timelyDecisionOfOrgan := .unknown }),
  sample "fe-authority-consumption" "Nach Ablauf der Verbrauchsdauer hat das zuständige Organ nicht unverzüglich gehandelt."
    (annulmentRules { authority with grounds := expired }),
  sample "fe-authority-consumption-timely" "Das zuständige Organ hat nach Ablauf unverzüglich über die Auflösung entschieden."
    (annulmentRules { authority with grounds := expired, decisionWithoutUndueDelay := .yes }),
  sample "fe-public-risk" "Die bestehende Stiftung gefährdet das Gemeinwohl. Die Gefahr ist auf andere Weise nicht abwendbar."
    (annulmentRules { authority with grounds := { failing with
      foundationThreatensPublicGood := .yes, threatCanBeAvertedByAnotherMeasure := .no } }),
  sample "fe-public-risk-remediable" "Eine andere Maßnahme ermöglicht die Abwendung der Gemeinwohlgefahr."
    (annulmentRules { authority with grounds := { failing with
      foundationThreatensPublicGood := .yes, threatCanBeAvertedByAnotherMeasure := .yes } }),
  sample "fe-administration-abroad" "Die Behörde kann die Rückverlegung des tatsächlich ins Ausland verlegten Verwaltungssitzes nicht rechtzeitig erreichen."
    (annulmentRules { authority with grounds := { failing with
      administrativeSeatAbroad := .yes, authorityCanRestoreDomesticSeatInReasonableTime := .no } }),
  sample "fe-can-restore-domestic-management" "Rückverlegung des Verwaltungssitzes ins Inland ist in angemessener Zeit durchsetzbar."
    (annulmentRules { authority with grounds := { failing with
      administrativeSeatAbroad := .yes, authorityCanRestoreDomesticSeatInReasonableTime := .yes } }),
  sample "fe-annulled" "Eine wirksame behördliche Aufhebung betrifft bei t=20 die bezeichnete Stiftung."
    (annulmentRules approvedAnnulment),
  sample "fe-insolvency-open" "Die Stiftung ist ab der wirksamen Insolvenzeröffnung bei t=13 aufgelöst."
    (insolvencyRules opening),
  sample "fe-insolvency-final-refusal" "Der bei t=11 erlassene Abweisungsbeschluss mangels Masse ist bei t=18 rechtskräftig."
    (insolvencyRules dismissed),
  sample "fe-insolvency-before-final-refusal" "Bei der Bewertung t=17 ist der Abweisungsbeschluss noch nicht rechtskräftig."
    (insolvencyRules { dismissed with grounds := { failing with assessmentTime := 17 } }) 17]

def package : Package := ⟨"foundation-ending", "Auflösung, Aufhebung und Insolvenz der Stiftung (§§ 87–87b BGB)", cases⟩

end GermanLegalLean.BGB.FoundationEnding
