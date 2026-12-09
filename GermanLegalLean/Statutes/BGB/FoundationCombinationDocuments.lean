import GermanLegalLean.Statutes.BGB.FoundationCombination
import GermanLegalLean.Statutes.BGB.Form

namespace GermanLegalLean.BGB.FoundationCombinationDocuments

open FoundationCombination (Plan)
open PerformanceBreach (Occurrence Record)

abbrev identitiesSource := "bgb.86c.1.1.1.names-and-legal-seats"
abbrev totalTransferSource := "bgb.86c.1.1.2.whole-asset-and-capital-transfer"
abbrev consequencesSource := "bgb.86c.1.2.claim-effects-and-protection"
abbrev newFormationSource := "bgb.86c.2.1.merger-and-formation"
abbrev contractSendingSource := "bgb.86c.3.1.document-to-beneficiary-in-time"
abbrev writtenFormSource := "bgb.86d.1.written-form"
abbrev notarialExceptionSource := "bgb.86d.1.no-311b-notarial-form"
abbrev orderContentsSource := "bgb.86e.1.1.analogous-order-contents"
abbrev hearingSource := "bgb.86e.2.1.prior-hearing"
abbrev warningSource := "bgb.86e.2.1.notice-on-possible-effects"

inductive DocumentKind
  | contract
  | supervisoryOrder
  | unknown
  deriving BEq, Repr

structure PartyEntry where
  identity : String
  statedName : String
  statedSeat : String
  agreesWithActualParty : Evidence := .unknown
  deriving Repr

structure Beneficiary where
  identity : String
  transferor : String
  enjoysCharterClaim : Evidence := .unknown
  contractEffectsAddressed : Evidence := .unknown
  proposedProtectionDescribed : Evidence := .unknown
  deriving Repr

def Beneficiary.namedClaim (b : Beneficiary) (f : Plan) : Guard := .all [
  .check "Person und die anspruchsbegründende übertragende Stiftung sind bezeichnet"
    (!b.identity.isEmpty && f.transferors.any (fun transferor => transferor.foundation == b.transferor)),
  .fact "Leistungsanspruch dieser Person beruht auf der Satzung der bezeichneten übertragenden Stiftung"
    b.enjoysCharterClaim [consequencesSource]]

structure Contents where
  plan : Plan
  document : String
  kind : DocumentKind
  documentsThisPlan : Evidence := .unknown
  parties : List PartyEntry
  wholeAssetClause : Evidence := .unknown
  capitalJoinsReceiverCapitalClause : Evidence := .unknown
  rosterOfBeneficiaryClaimsComplete : Evidence := .unknown
  beneficiaries : List Beneficiary := []
  mergerIncludesCreationTransaction : Evidence := .unknown
  statutoryFormFacts : Form.Facts := {}
  formEvidenceCoversRequiredSignatories : Evidence := .unknown
  deriving Repr

def Contents.scope (c : Contents) : Guard := .all [
  c.plan.sameParties, .any [c.plan.addition, c.plan.merger],
  .check "Geprüfte Vertrags- oder Bescheidfassung bezeichnet" (!c.document.isEmpty),
  .fact "Das Dokument betrifft genau dieses Vorhaben und diese Beteiligten" c.documentsThisPlan
    [identitiesSource, orderContentsSource]]

def Contents.is (c : Contents) (kind : DocumentKind) (source : String) : Guard :=
  if c.kind == .unknown then .fact "Konkrete Verfahrensart für das Dokument geklärt" .unknown [source]
  else .check "Das Dokument ist dem gesetzlich bezeichneten Verfahrensweg zugeordnet" (c.kind == kind)

def Contents.partyDetails (c : Contents) : Guard :=
  let required := c.plan.receivingFoundation :: c.plan.transferors.map (·.foundation)
  let actual := c.parties.map (·.identity)
  .all [.fact "Beteiligtenidentitäten sind je einmal erfasst"
      (if actual.eraseDups.length == actual.length then .yes else .disputed) [identitiesSource],
    .check "Für jeden beteiligten Rechtsträger gibt es einen Dokumenteintrag und umgekehrt"
      (required.all actual.contains && actual.all required.contains),
    .all (c.parties.map fun party => .all [
      .check "Name und Sitz der bezeichneten beteiligten Stiftung stehen im Dokument"
        (!party.statedName.isEmpty && !party.statedSeat.isEmpty),
      .fact "Die Angaben sind auf diese beteiligte Stiftung bezogen" party.agreesWithActualParty [identitiesSource]])]

def Contents.assetDetails (c : Contents) : Guard := .all [
  .fact "Dokument bestimmt Übertragung des gesamten Stiftungsvermögens"
    c.wholeAssetClause [totalTransferSource],
  .fact "Dokument ordnet den Grundstock dem Grundstock der übernehmenden Stiftung zu"
    c.capitalJoinsReceiverCapitalClause [totalTransferSource]]

def Contents.beneficiaryDetails (c : Contents) : Guard := .all [
  .fact "Rechtlich einschlägige satzungsmäßige Ansprüche sind vollständig erfasst"
    (match c.rosterOfBeneficiaryClaimsComplete with | .no => .unknown | other => other) [consequencesSource],
  .all (c.beneficiaries.map fun b => .any [
    .deny (b.namedClaim c.plan),
    .all [b.namedClaim c.plan,
      .fact "Dokument benennt belegte Auswirkungen des Vorhabens auf die Ansprüche"
        b.contractEffectsAddressed [consequencesSource],
      .fact "Dokument beschreibt Maßnahmen zur Wahrung der bezeichneten Rechte"
        b.proposedProtectionDescribed [consequencesSource]]])]

def Contents.formationDetails (c : Contents) : Guard := .fact
  "Stiftungsgeschäft zur Errichtung der neuen übernehmenden Stiftung im Dokument enthalten"
  c.mergerIncludesCreationTransaction [newFormationSource]

def Contents.meetsMinimum (c : Contents) : Guard := .all [
  c.partyDetails, c.assetDetails, c.beneficiaryDetails,
  .any [c.plan.addition, .all [c.plan.merger, c.formationDetails]]]

def documentRules (c : Contents) : List (Branch String) :=
  let s := c.document
  let scope := c.scope
  let contract := Guard.all [scope, c.is .contract writtenFormSource]
  let supervisoryOrder := Guard.all [scope, c.is .supervisoryOrder orderContentsSource]
  let applyContents := Guard.any [contract, supervisoryOrder]
  [⟨"names-and-seats-of-all-parties-are-in-document", [identitiesSource], s,
    "Name und Sitz aller beteiligten Stiftungen sind der geprüften Fassung zugeordnet und darin angegeben.",
    .all [applyContents, c.partyDetails], none⟩,
   ⟨"provisions-cover-asset-and-capital-transfer", [totalTransferSource], s,
    "Die Fassung enthält den Gesamtvermögenstransfer und die Zuordnung zum Grundstock der übernehmenden Stiftung.",
    .all [applyContents, c.assetDetails], none⟩,
   ⟨"document-covers-effects-and-protective-measures-for-beneficiaries", [consequencesSource], s,
    "Die Auswirkungen und vorgesehenen Maßnahmen zur Wahrung der satzungsmäßigen Leistungsansprüche sind vollständig festgehalten.",
    .all [applyContents, c.beneficiaryDetails], none⟩,
   ⟨"merger-includes-formation-transaction", [newFormationSource], s,
    "Der Zusammenlegungstext enthält auch das Stiftungsgeschäft für die neue übernehmende Stiftung.",
    .all [applyContents, c.plan.merger, c.formationDetails], none⟩,
   ⟨"written-form-suffices-for-contract", [writtenFormSource], s,
    "Der Zulegungs- oder Zusammenlegungsvertrag bedarf der Schriftform.", contract, none⟩,
   ⟨"contract-satisfies-written-form", [writtenFormSource], s,
    "Die konkrete Vertragsfassung erfüllt die nach §§ 126 ff. geprüfte Schriftform.",
    .all [contract, Form.writtenForm c.statutoryFormFacts,
      .fact "Formbelege erfassen alle für den Vertrag erforderlichen Erklärungen"
        c.formEvidenceCoversRequiredSignatories [writtenFormSource]], none⟩,
   ⟨"section-311b-notarial-form-does-not-apply", [notarialExceptionSource], s,
    "Die Vorgaben des § 311b Abs. 1 bis 3 über besondere Vertragsform sind hier kraft § 86d ausgeschlossen.",
    contract, none⟩,
   ⟨"supervisory-order-must-have-analogous-contents", [orderContentsSource], s,
    "Für den Inhalt der behördlichen Entscheidung gilt § 86c Abs. 1 und 2 entsprechend.",
    supervisoryOrder, none⟩,
   ⟨"supervisory-order-satisfies-analogous-minimum", [orderContentsSource], s,
    "Die verwaltungsrechtliche Entscheidung enthält die entsprechend notwendigen Angaben.",
    .all [supervisoryOrder, c.meetsMinimum], none⟩,
   ⟨"contract-satisfies-content-minimum", [identitiesSource, totalTransferSource, consequencesSource, newFormationSource], s,
    "Der Vertrag erfüllt den für dieses Vorhaben geltenden Mindestinhalt.", .all [contract, c.meetsMinimum], none⟩]

structure NoticeEntry where
  act : Occurrence
  coversThisPersonTransferorAndDocument : Evidence := .unknown
  deliveredByClaimBearingTransferor : Evidence := .unknown
  deriving Repr

structure CalendarBoundary where
  latestDay : Option Tick := none
  legallyDeterminedForThatEvent : Evidence := .unknown
  deriving Repr

def CalendarBoundary.matches (b : CalendarBoundary) (earlier later : Tick) (source : String) : Guard := .all [
  .fact "Der kalendarische Mindestmonat wurde rechtlich für genau dieses Bezugsereignis bestimmt"
    b.legallyDeterminedForThatEvent [source],
  match b.latestDay with
  | some day => .check s!"Ereignis t={earlier} liegt bis zur Monatsgrenze t={day} vor Bezug t={later}"
      (earlier ≤ day && day < later)
  | none => .fact "Letzter zulässiger Kalendertag der Zuleitung beziehungsweise Anhörung" .unknown [source]]

structure Participation where
  content : Contents
  beneficiary : Beneficiary
  contractDelivered : Record NoticeEntry := {}
  approvalRequest : Record Occurrence := {}
  requestRelatesToThisContract : Evidence := .unknown
  deliveryDeadline : CalendarBoundary := {}
  hearingAct : Record NoticeEntry := {}
  administrativeDecision : Record Occurrence := {}
  decisionRelatesToThisDocument : Evidence := .unknown
  hearingDeadline : CalendarBoundary := {}
  informedOfConsequences : Evidence := .unknown
  deriving Repr

def Participation.contractDeliveryAt (c : Participation) (time : Tick) : Guard :=
  c.contractDelivered.guard "Zuleitung des bezeichneten Vertrags an die anspruchsberechtigte Person" [contractSendingSource] fun h =>
    .all [h.act.observed time "Rechtlich zugeordnete Vertragszuleitung" [contractSendingSource],
      .fact "Zuleitung betrifft diese Person, ihre Stiftung und dieselbe Vertragsfassung"
        h.coversThisPersonTransferorAndDocument [contractSendingSource],
      .fact "Zuleitung erfolgt durch die Stiftung, deren Satzung den Anspruch begründet"
        h.deliveredByClaimBearingTransferor [contractSendingSource],
      c.deliveryDeadline.matches h.act.atTime time contractSendingSource]

def Participation.priorHearingAt (c : Participation) (time : Tick) : Guard :=
  c.hearingAct.guard "Einschlägige Anhörung dieser anspruchsberechtigten Person" [hearingSource] fun h =>
    .all [h.act.observed time "Wirksame behördliche Anhörung" [hearingSource],
      .fact "Anhörung bezieht sich auf diese Person, die betroffene Stiftung und das geprüfte Vorhaben"
        h.coversThisPersonTransferorAndDocument [hearingSource],
      c.hearingDeadline.matches h.act.atTime time hearingSource]

def participationRules (c : Participation) : List (Branch String) :=
  let now := c.content.plan.asOf
  let s := s!"{c.content.document} · {c.beneficiary.identity} · {c.beneficiary.transferor}"
  let scope := Guard.all [c.content.scope, c.beneficiary.namedClaim c.content.plan]
  let contract := Guard.all [scope, c.content.is .contract contractSendingSource]
  let order := Guard.all [scope, c.content.is .supervisoryOrder hearingSource]
  let hearing := c.administrativeDecision.guard "Entscheidung über dasselbe Vorhaben" [hearingSource] fun entry =>
    .all [entry.observed now "Behördliche Entscheidung zum Vorhaben" [hearingSource],
      .fact "Entscheidung betrifft dieselbe Fassung" c.decisionRelatesToThisDocument [hearingSource],
      c.priorHearingAt entry.atTime]
  let warned := Guard.fact "Mögliche Folgen für den satzungsmäßigen Anspruch wurden benannt"
    c.informedOfConsequences [warningSource]
  [⟨"claim-bearing-foundation-must-send-contract", [contractSendingSource], s,
    "Die Stiftung, deren Satzung den Anspruch trägt, muss dieser Person den Vertrag vor dem Genehmigungsantrag zuleiten.",
    contract, none⟩,
   ⟨"beneficiary-received-matching-contract-in-time", [contractSendingSource], s,
    "Die anspruchsberechtigte Person erhielt den konkreten Vertrag spätestens einen Monat vor dem zugeordneten Genehmigungsantrag.",
    .all [contract, c.approvalRequest.guard "Beantragung der Genehmigung desselben Vertrags"
      [contractSendingSource] fun entry => .all [
        entry.observed now "Genehmigung für den geprüften Vertrag beantragt" [contractSendingSource],
        .fact "Antrag betrifft diese Vertragsfassung" c.requestRelatesToThisContract [contractSendingSource],
        c.contractDeliveryAt entry.atTime]], c.contractDelivered.selected.map (·.act.atTime)⟩,
   ⟨"authority-must-hear-and-inform-before-decision", [hearingSource, warningSource], s,
    "Die Behörde muss die anspruchsberechtigte Person fristgerecht anhören und auf die möglichen Anspruchsfolgen hinweisen.",
    order, none⟩,
   ⟨"hearing-took-place-at-least-one-month-before-order", [hearingSource], s,
    "Die Anhörung dieser Person lag mindestens einen Monat vor der zugehörigen Entscheidung.",
    .all [order, hearing], c.hearingAct.selected.map (·.act.atTime)⟩,
   ⟨"beneficiary-was-warned-of-possible-claim-effects", [warningSource], s,
    "Mit der zugehörigen Anhörung sind die möglichen Folgen für den satzungsmäßigen Anspruch behandelt worden.",
    .all [order, c.hearingAct.guard "Wirksame Anhörung mit auf diesen Anspruch bezogenem Folgenhinweis"
      [warningSource] fun entry => .all [
        entry.act.observed now "Erteilte Anhörung und Folgenhinweis" [warningSource],
        .fact "Hinweis gehört zu dieser Person, Stiftung und Fassung"
          entry.coversThisPersonTransferorAndDocument [warningSource],
        warned]], c.hearingAct.selected.map (·.act.atTime)⟩,
   ⟨"order-observed-hearing-and-warning-requirements", [hearingSource, warningSource], s,
    "Die wahrgenommene Anhörung mit Anspruchshinweis erfüllt für diese Person die Verfahrensvoraussetzungen.",
    .all [order, hearing, warned], c.hearingAct.selected.map (·.act.atTime)⟩]

private def happened (name : String) (atTime : Tick) : Occurrence := ⟨name, atTime, .yes⟩

private def only (entry : α) : Record α := ⟨some entry, .yes⟩

private def absent : Record α := ⟨none, .yes⟩

private def party (identity seat : String) : PartyEntry := ⟨identity, identity, seat, .yes⟩

private def paperSignature : Form.DeclarationFacts := {
  actualDocument := .yes, handwrittenNameSignature := .yes }

def entitled : Beneficiary := {
  identity := "Leistungsberechtigte Person P", transferor := FoundationCombination.donor.foundation,
  enjoysCharterClaim := .yes, contractEffectsAddressed := .yes, proposedProtectionDescribed := .yes }

def contract : Contents := {
  plan := FoundationCombination.addition, document := "Vertrag zu Z1, Fassung A", kind := .contract,
  documentsThisPlan := .yes,
  parties := [party FoundationCombination.donor.foundation "Fulda",
    party FoundationCombination.addition.receivingFoundation "Marburg"],
  wholeAssetClause := .yes, capitalJoinsReceiverCapitalClause := .yes,
  rosterOfBeneficiaryClaimsComplete := .yes, beneficiaries := [entitled],
  statutoryFormFacts := {
    declarations := .bilateral paperSignature paperSignature, samePaperDocument := .yes },
  formEvidenceCoversRequiredSignatories := .yes }

def mergerContract : Contents := {
  contract with
  plan := FoundationCombination.merger, document := "Zusammenlegungsvertrag M1",
  parties := [party FoundationCombination.donor.foundation "Fulda",
    party FoundationCombination.otherDonor.foundation "Marburg",
    party FoundationCombination.merger.receivingFoundation "Gießen"],
  mergerIncludesCreationTransaction := .yes }

def disclosed : Participation := {
  content := contract, beneficiary := entitled,
  contractDelivered := only ⟨happened "Zuleitung des geprüften Vertrags" 8, .yes, .yes⟩,
  approvalRequest := only (happened "Antrag auf Genehmigung desselben Vertrags" 18),
  requestRelatesToThisContract := .yes, deliveryDeadline := ⟨some 8, .yes⟩,
  hearingAct := absent, administrativeDecision := absent }

def administrative : Participation := {
  disclosed with
  content := { contract with kind := .supervisoryOrder, document := "Behördlicher Zulegungsbescheid Z1" },
  contractDelivered := absent, approvalRequest := absent,
  hearingAct := only ⟨happened "Anhörung der bezeichneten Person" 8, .yes, .unknown⟩,
  administrativeDecision := only (happened "Behördliche Entscheidung zum identischen Vorhaben" 18),
  decisionRelatesToThisDocument := .yes, hearingDeadline := ⟨some 8, .yes⟩,
  informedOfConsequences := .yes }

private def status (branches : List (Branch String)) (key : String) : Option Evidence :=
  (branches.find? fun branch => branch.id == key).map fun branch =>
    if branch.supported then .yes else if branch.guard.established false then .no else .unknown

theorem combinationDocumentsRespectVersionsAndStatutoryMinimum :
    status (documentRules contract) "contract-satisfies-content-minimum" = some .yes ∧
    status (documentRules { contract with parties := [] }) "contract-satisfies-content-minimum" = some .no ∧
    status (documentRules { contract with capitalJoinsReceiverCapitalClause := .no })
      "provisions-cover-asset-and-capital-transfer" = some .no ∧
    status (documentRules { contract with beneficiaries := [{ entitled with proposedProtectionDescribed := .no }] })
      "document-covers-effects-and-protective-measures-for-beneficiaries" = some .no ∧
    status (documentRules { contract with rosterOfBeneficiaryClaimsComplete := .unknown })
      "contract-satisfies-content-minimum" = some .unknown ∧
    status (documentRules mergerContract) "contract-satisfies-content-minimum" = some .yes ∧
    status (documentRules { mergerContract with mergerIncludesCreationTransaction := .no })
      "contract-satisfies-content-minimum" = some .no := by decide

theorem writtenFormAndOrderContentsFollowSeparateRoutes :
    status (documentRules contract) "contract-satisfies-written-form" = some .yes ∧
    status (documentRules contract) "section-311b-notarial-form-does-not-apply" = some .yes ∧
    status (documentRules { contract with formEvidenceCoversRequiredSignatories := .unknown })
      "contract-satisfies-written-form" = some .unknown ∧
    status (documentRules { contract with formEvidenceCoversRequiredSignatories := .no })
      "contract-satisfies-written-form" = some .no ∧
    status (documentRules administrative.content) "supervisory-order-satisfies-analogous-minimum" = some .yes ∧
    status (documentRules administrative.content) "contract-satisfies-written-form" = some .no ∧
    status (documentRules { mergerContract with
      kind := .supervisoryOrder, mergerIncludesCreationTransaction := .no })
      "supervisory-order-satisfies-analogous-minimum" = some .no := by decide

theorem dispatchRespectsBeneficiaryResponsibleEntityAndMonthBoundary :
    status (participationRules disclosed) "beneficiary-received-matching-contract-in-time" = some .yes ∧
    status (participationRules { disclosed with
      contractDelivered := only ⟨happened "Spätere Zuleitung" 9, .yes, .yes⟩ })
      "beneficiary-received-matching-contract-in-time" = some .no ∧
    status (participationRules { disclosed with
      contractDelivered := only ⟨happened "Zuleitung durch falsche Stiftung" 8, .yes, .no⟩ })
      "beneficiary-received-matching-contract-in-time" = some .no ∧
    status (participationRules { disclosed with requestRelatesToThisContract := .no })
      "beneficiary-received-matching-contract-in-time" = some .no ∧
    status (participationRules { disclosed with deliveryDeadline := {} })
      "beneficiary-received-matching-contract-in-time" = some .unknown := by decide

theorem officialHearingAndWarningRemainIndependentlyCheckable :
    status (participationRules administrative) "hearing-took-place-at-least-one-month-before-order" = some .yes ∧
    status (participationRules administrative) "order-observed-hearing-and-warning-requirements" = some .yes ∧
    status (participationRules { administrative with informedOfConsequences := .no })
      "hearing-took-place-at-least-one-month-before-order" = some .yes ∧
    status (participationRules { administrative with informedOfConsequences := .no })
      "order-observed-hearing-and-warning-requirements" = some .no ∧
    status (participationRules { administrative with
      hearingAct := only ⟨happened "Anhörung nach Monatsgrenze" 9, .yes, .unknown⟩ })
      "order-observed-hearing-and-warning-requirements" = some .no ∧
    status (participationRules { administrative with
      hearingAct := only ⟨happened "Anhörung zu anderem Vorhaben" 8, .no, .unknown⟩ })
      "order-observed-hearing-and-warning-requirements" = some .no ∧
    status (participationRules { administrative with hearingDeadline := {} })
      "order-observed-hearing-and-warning-requirements" = some .unknown := by decide

private def sample (id description : String) (branches : List (Branch String)) : PackageCase :=
  ⟨id, description, branches, some 20, [], []⟩

def cases : List PackageCase := [
  sample "fcd-contract" "Schriftlicher Vertrag der Stiftungen mit dem gesetzlichen Mindestinhalt." (documentRules contract),
  sample "fcd-omitted-party" "Namen und Sitze der beteiligten Stiftungen fehlen im Vertragsdokument."
    (documentRules { contract with parties := [] }),
  sample "fcd-missing-capital-clause" "Die Regelung zum Grundstock der übernehmenden Stiftung fehlt."
    (documentRules { contract with capitalJoinsReceiverCapitalClause := .no }),
  sample "fcd-beneficiary-measures-missing" "Der Vertrag beschreibt die Auswirkungen, aber keine zum Schutz der Rechte vorgesehenen Maßnahmen."
    (documentRules { contract with beneficiaries := [{ entitled with proposedProtectionDescribed := .no }] }),
  sample "fcd-incomplete-claim-archive" "Die satzungsmäßigen Anspruchsberechtigten sind noch nicht vollständig ermittelt."
    (documentRules { contract with rosterOfBeneficiaryClaimsComplete := .unknown }),
  sample "fcd-merger-includes-formation" "Der Zusammenlegungsvertrag enthält das Stiftungsgeschäft für die neu zu errichtende Stiftung."
    (documentRules mergerContract),
  sample "fcd-merger-no-formation" "Dem Zusammenlegungsvertrag fehlt das Stiftungsgeschäft der neu zu errichtenden Stiftung."
    (documentRules { mergerContract with mergerIncludesCreationTransaction := .no }),
  sample "fcd-signatory-scope-open" "Formnachweise liegen vor. Ob sie alle erforderlichen Vertragsbeteiligten erfassen, ist ungeklärt."
    (documentRules { contract with formEvidenceCoversRequiredSignatories := .unknown }),
  sample "fcd-delivery-last-day" "Die anspruchsbegründende Stiftung leitet ihrer Anspruchsberechtigten den Vertrag an der rechtlich bestimmten letzten Zeitmarke zu."
    (participationRules disclosed),
  sample "fcd-delivery-too-late" "Die Vertragszuleitung liegt eine Zeitmarke nach dem rechtlich bestimmten letzten Tag."
    (participationRules { disclosed with
      contractDelivered := only ⟨happened "Spätere Zuleitung" 9, .yes, .yes⟩ }),
  sample "fcd-delivery-by-other-party" "Die Zuleitung erfolgt durch eine andere Stiftung als diejenige, deren Satzung den Anspruch begründet."
    (participationRules { disclosed with
      contractDelivered := only ⟨happened "Zuleitung durch anderes Organ" 8, .yes, .no⟩ }),
  sample "fcd-delivery-deadline-open" "Die rechtlich richtige Monatsgrenze ist ungeklärt."
    (participationRules { disclosed with deliveryDeadline := {} }),
  sample "fcd-order-contents" "Der behördliche Zulegungsbescheid weist den entsprechend anzuwendenden Mindestinhalt auf."
    (documentRules administrative.content),
  sample "fcd-order-absent-merger-formation" "Die behördliche Zusammenlegungsentscheidung enthält kein Stiftungsgeschäft für die neue Stiftung."
    (documentRules { mergerContract with kind := .supervisoryOrder, mergerIncludesCreationTransaction := .no }),
  sample "fcd-hearing" "Die Behörde hört die Person fristgerecht an und weist auf die möglichen Anspruchsfolgen hin."
    (participationRules administrative),
  sample "fcd-no-warning" "Fristgerechte Anhörung ohne Hinweis auf mögliche Folgen für den satzungsmäßigen Anspruch."
    (participationRules { administrative with informedOfConsequences := .no }),
  sample "fcd-hearing-too-late" "Die Anhörung erfolgt nach Ablauf der rechtlich bestimmten Mindestfrist, der Hinweis liegt vor."
    (participationRules { administrative with
      hearingAct := only ⟨happened "Anhörung nach Monatsgrenze" 9, .yes, .unknown⟩ }),
  sample "fcd-hearing-deadline-open" "Die Anhörung ist dokumentiert. Die rechtlich maßgebliche Monatsgrenze bleibt offen."
    (participationRules { administrative with hearingDeadline := {} })]

def package : Package := ⟨"foundation-combination-documents",
  "Vertrag, Form und Beteiligung bei Stiftungszusammenschlüssen (§§ 86c–86e BGB)", cases⟩

end GermanLegalLean.BGB.FoundationCombinationDocuments
