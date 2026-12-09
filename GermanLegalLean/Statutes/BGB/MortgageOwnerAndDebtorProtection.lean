import GermanLegalLean.Statutes.BGB.MortgageDefensesAndDocumentRequirements

namespace GermanLegalLean.BGB.MortgageOwnerAndDebtorProtection

open AvoidanceGrounds (Moment Observation)
open MortgageEstablishmentAndScope (MortgageRef Money)
open MortgageDefensesAndDocumentRequirements (AssertionKind ClaimSlice HypothecAssertion DocumentReview DocumentRejection)

abbrev personalDocumentsSource := "bgb.1161.1.document-requirements-extend-to-personal-claim"
abbrev lostLetterSource := "bgb.1162.1.lost-certificate-may-be-invalidated"
abbrev destroyedLetterSource := "bgb.1162.1.destroyed-certificate-may-be-invalidated"
abbrev neverAroseSource := "bgb.1163.1.1.owner-holds-hypothec-if-claim-never-arose"
abbrev extinguishmentSource := "bgb.1163.1.2.owner-acquires-hypothec-after-extinction-of-claim"
abbrev untilDeliverySource := "bgb.1163.2.1.owner-holds-letter-hypothec-until-delivery"
abbrev recourseTransferSource := "bgb.1164.1.1.hypothec-transfers-to-debtor-according-to-recourse"
abbrev debtorPrioritySource := "bgb.1164.1.2.owner-cannot-prejudice-debtors-part"
abbrev mergerSource := "bgb.1164.2.1.merger-of-claim-and-debt-equivalent-to-satisfaction"
abbrev waiverReleaseSource := "bgb.1165.1.release-to-extent-of-recourse-impaired-by-waiver"
abbrev cancellationReleaseSource := "bgb.1165.1.release-to-extent-of-recourse-impaired-by-cancellation"
abbrev priorityReleaseSource := "bgb.1165.1.release-to-extent-of-recourse-impaired-by-priority-grant"
abbrev refusalSource := "bgb.1166.1.refusal-of-satisfaction-to-extent-of-notification-damage"
abbrev impracticabilitySource := "bgb.1166.2.notice-may-be-omitted-if-impracticable"

private def premise (label : String) (value : Evidence) (refs : List String) : Guard := .fact label value refs
private def gap (label : String) (refs : List String) : Guard := premise label .unknown refs
private def asTick (o : Observation) : Option Tick := o.when?.bind Moment.tick?
private def sameMoment (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a
private def branch (id : String) (refs : List String) (subject outcome : String) (guard : Guard)
    (event : Observation := .unknown) : Branch String := ⟨id, refs, subject, outcome, guard, asTick event⟩

private def order (earlier later : Observation) (refs : List String) (strict : Bool := false) : Guard :=
  let label := if strict then "Bezeichneter erster Vorgang liegt vor dem zweiten" else "Bezeichneter erster Vorgang liegt spätestens beim zweiten vor"
  match earlier, later with
  | .occurred a, .occurred b =>
    if strict && sameMoment a b then gap (label ++ ". Reihenfolge an gleicher Zeitmarke ist offen") refs
    else .check label (a.noLaterThan b)
  | .disputed, _ | _, .disputed => premise label .disputed refs
  | .absent, _ | _, .absent => premise label .no refs
  | _, _ => gap label refs

private def useObserved (o : Observation) (refs : List String) (label : String) (check : Moment → Guard) : Guard :=
  match o with
  | .occurred atTime => check atTime
  | .absent => .bottom
  | .unknown => gap label refs
  | .disputed => premise label .disputed refs

private def optionalGround (label : String) (checked : Evidence) (refs : List String) : Guard :=
  premise label (match checked with | .no => .unknown | other => other) refs

structure PersonalDemand where
  assertion : HypothecAssertion
  debtor : String
  actualPersonalDebtorAtAssertion : Evidence := .unknown
  actualPersonalCreditorAtAssertion : Evidence := .unknown
  concernsPersonalClaimAsSuch : Evidence := .unknown
  deriving Repr

private def kindGuard (s : HypothecAssertion) (expected : AssertionKind) (refs : List String) : Guard :=
  match s.kind with
  | .unknown => gap "Der Vorgang ist als Verlangen, Kündigung oder Mahnung einzuordnen" refs
  | .disputed => premise "Art der konkret zugeordneten Handlung ist streitig" .disputed refs
  | actual => .check "Der bezeichnete Vorgang gehört zur geprüften Handlungskategorie" (actual == expected)

def PersonalDemand.guard (a : PersonalDemand) (m : MortgageRef) (p : ClaimSlice) : Guard :=
  let s := a.assertion
  let refs := [personalDocumentsSource]
  .all [p.scope m refs,
    .check "Die bezeichnete Handlung betrifft dieselbe gesicherte Forderung, Hypothek und dasselbe Grundstück"
      (!s.id.isEmpty && s.mortgage == m.id && s.land == m.land.id && s.slice == p.id &&
        !s.creditor.isEmpty && !s.toOwner.isEmpty && s.creditor != s.toOwner),
    s.received.seen m.asOf "Geltendmachung der konkret bezeichneten persönlichen Forderung" refs,
    premise "Die empfangende Person ist beim maßgeblichen Vorgang Eigentümer dieses Grundstücks" s.ownerAtThisAct refs,
    if a.debtor.isEmpty then gap "Persönlicher Schuldner ist im maßgeblichen Zeitraum zu bezeichnen" refs
    else .check "Persönlicher Schuldner ist gerade die Person des Eigentümers bei dieser Geltendmachung" (a.debtor == s.toOwner),
    premise "Die bezeichnete Person ist bei dieser Handlung tatsächlich der persönliche Schuldner" a.actualPersonalDebtorAtAssertion refs,
    premise "Der Handelnde ist bei diesem Vorgang Inhaber der geprüften persönlichen Forderung" a.actualPersonalCreditorAtAssertion refs,
    premise "Der konkret bezeichnete Vorgang macht die persönliche Forderung geltend" a.concernsPersonalClaimAsSuch refs]

private def scopeOfPersonalDocuments (a : PersonalDemand) (m : MortgageRef) (p : ClaimSlice) (r : DocumentReview) : Guard :=
  let refs := [personalDocumentsSource]
  let letterCase : Evidence := match r.letter with
    | .letter .. => .yes
    | .book .yes => .no
    | .book .disputed | .disputed => .disputed
    | .book _ | .unknown => .unknown
  .all [a.guard m p,
    premise "Für die bezeichnete Hypothekenposition ist die Erteilung des Briefs nicht ausgeschlossen" letterCase refs,
    useObserved a.assertion.received refs "Einordnung dieser Einzelforderung nach § 1159 bei der Geltendmachung" fun t =>
      .deny (p.section1159 r.arrears t)]

def personalPursuitDocumentRules (a : PersonalDemand) (m : MortgageRef) (p : ClaimSlice) (r : DocumentReview) :
    List (Branch String) :=
  let s := a.assertion
  let refs := [personalDocumentsSource]
  let applicable := Guard.all [scopeOfPersonalDocuments a m p r, kindGuard s .pursuit refs]
  [branch "1161-owner-debtor-may-object-to-personal-claim-for-missing-letter"
      (refs ++ [MortgageDefensesAndDocumentRequirements.presentLetterSource]) s.id
      "Der persönlich haftende Grundstückseigentümer kann dieser Geltendmachung der persönlichen Forderung wegen fehlenden Hypothekenbriefs widersprechen."
      (.all [applicable, r.missingLetter m s]) s.received,
   branch "1161-owner-debtor-may-object-to-personal-claim-for-missing-chain"
      (refs ++ [MortgageDefensesAndDocumentRequirements.presentChainSource]) s.id
      "Der persönlich haftende Grundstückseigentümer kann der Geltendmachung wegen fehlender Urkunden des konkret nicht eingetragenen Gläubigers widersprechen."
      (.all [applicable, r.missingRequiredChain m s]) s.received,
   branch "1161-1160-1159-exception-for-personal-claim" (refs ++ [MortgageDefensesAndDocumentRequirements.documentExceptionSource]) p.id
      "Die Ausnahme für diesen Anspruch nach § 1159 gilt auch bei der Geltendmachung der persönlichen Forderung."
      (.all [a.guard m p,
        useObserved s.received refs "Rechtsstand des besonderen Rückstands- oder Kostenanspruchs bei der persönlichen Geltendmachung"
          (p.section1159 r.arrears)]) s.received]

private def personalRejectionGuard (s : HypothecAssertion) (m : MortgageRef) (r : DocumentReview)
    (d : DocumentRejection) : Guard :=
  let refs := [personalDocumentsSource]
  let lack := match d.reason with
    | .letterNotProduced => r.missingLetter m s
    | .chainNotProduced => r.missingRequiredChain m s
    | .missingBoth => .any [r.missingLetter m s, r.missingRequiredChain m s]
    | .unrelated => .bottom
    | .unknown => gap "Zurückweisung wegen der konkret fehlenden Urkunde" refs
    | .disputed => premise "Grund der Zurückweisung ist streitig" .disputed refs
  .all [.check "Zurückweisung betrifft diese Handlung und stammt vom persönlich haftenden Eigentümer"
      (d.assertion == s.id && d.owner == s.toOwner && d.toCreditor == s.creditor),
    d.event.seen m.asOf "Der persönlich haftende Eigentümer weist diese Handlung zurück" refs,
    order s.received d.event refs,
    premise "Zurückweisung ist für genau diese Handlung rechtlich wirksam" d.legallyEffectiveRefusal refs,
    premise "Die Zurückweisung ist rechtlich als unverzüglich festgestellt" d.unexcusedDelayExcluded refs, lack]

def personalNoticeDocumentRules (a : PersonalDemand) (m : MortgageRef) (p : ClaimSlice) (r : DocumentReview)
    (d : DocumentRejection) : List (Branch String) :=
  let s := a.assertion
  let refs := [personalDocumentsSource]
  let base := Guard.all [scopeOfPersonalDocuments a m p r, personalRejectionGuard s m r d]
  [branch "1161-owners-prompt-document-rejection-invalidates-personal-termination"
      (refs ++ [MortgageDefensesAndDocumentRequirements.ineffectiveNoticeSource]) s.id
      "Die Kündigung gegenüber dem persönlich haftenden Eigentümer ist in der persönlichen Forderungsbeziehung wegen fehlender Urkunde und darauf bezogener unverzüglicher Zurückweisung unwirksam."
      (.all [base, kindGuard s .termination refs]) s.received,
   branch "1161-owners-prompt-document-rejection-invalidates-personal-reminder"
      (refs ++ [MortgageDefensesAndDocumentRequirements.ineffectiveReminderSource]) s.id
      "Die Mahnung gegenüber dem persönlich haftenden Eigentümer ist in der persönlichen Forderungsbeziehung wegen fehlender Urkunde und darauf bezogener unverzüglicher Zurückweisung unwirksam."
      (.all [base, kindGuard s .reminder refs]) s.received]

inductive LetterLoss where
  | lost (legallyLostForThisCertificate : Evidence)
  | destroyed (actuallyDestroyed : Evidence)
  | merelyNotPresented | unknown | disputed
  deriving Repr

structure InstrumentDossier where
  id : String
  mortgage : String
  land : String
  paper : String
  issuingOffice : String
  issued : Observation := .unknown
  incident : Observation := .unknown
  originalForThisMortgage : Evidence := .unknown
  kind : LetterLoss := .unknown
  lossGroundLegallyContinues : Evidence := .unknown
  deriving Repr

private def InstrumentDossier.ground (d : InstrumentDossier) (m : MortgageRef) (destroyed : Bool) : Guard :=
  let refs := [if destroyed then destroyedLetterSource else lostLetterSource]
  let occurred := match d.kind with
    | .lost verified => if destroyed then Guard.bottom else
        premise "Der einschlägige Originalbrief ist im Sinne des Aufgebotsrechts abhandengekommen" verified refs
    | .destroyed verified => if destroyed then
        premise "Der einschlägige Originalbrief wurde tatsächlich vernichtet" verified refs else Guard.bottom
    | .merelyNotPresented => .bottom
    | .unknown => gap "Art des Verlusts oder der Vernichtung des Hypothekenbriefs" refs
    | .disputed => premise "Abhandenkommen oder Vernichtung dieses Briefs ist streitig" .disputed refs
  .all [m.guard, .check "Ausgefallenes Original und zugeordnete Hypothek sind bestimmt"
      (!d.id.isEmpty && d.mortgage == m.id && d.land == m.land.id && !d.paper.isEmpty && !d.issuingOffice.isEmpty),
    d.issued.seen m.asOf "Der geprüfte Hypothekenbrief ist erteilt worden" refs,
    d.incident.seen m.asOf "Der einschlägige Verlust- oder Vernichtungsvorgang ist zeitlich belegt" refs,
    order d.issued d.incident refs,
    premise "Gerade dieser Originalbrief ist für die bezeichnete Hypothek ausgestellt worden" d.originalForThisMortgage refs,
    occurred]

structure AnnulmentProceeding where
  id : String
  incident : String
  mortgage : String
  paper : String
  court : String
  applicant : String
  filed : Observation := .unknown
  procedureLegallyRelevant : Evidence := .unknown
  ruling : Observation := .unknown
  effectiveAt : Observation := .unknown
  rulingActuallyDeclaresTheCertificateVoid : Evidence := .unknown
  deriving Repr

def annulmentRules (m : MortgageRef) (d : InstrumentDossier) (a : AnnulmentProceeding) : List (Branch String) :=
  let lost := d.ground m false
  let ruined := d.ground m true
  let refs := [lostLetterSource, destroyedLetterSource]
  let stillGround := premise "Aufgebotsgrund besteht bei der betrachteten aktuellen Antragslage"
    d.lossGroundLegallyContinues refs
  let declared := Guard.all [.any [lost, ruined],
    .check "Aufgebotsverfahren betrifft die identische, ausgefallene Urkunde und bezeichnete Beteiligte"
      (!a.id.isEmpty && a.incident == d.id && a.mortgage == m.id &&
        a.paper == d.paper && !a.court.isEmpty && !a.applicant.isEmpty),
    a.filed.seen m.asOf "Antrag auf Kraftloserklärung ist gestellt" refs,
    order d.incident a.filed refs,
    premise "Zuständigkeit, Antragsbefugnis und einschlägiges Aufgebotsverfahren sind rechtlich festgestellt"
      a.procedureLegallyRelevant refs,
    a.ruling.seen m.asOf "Tatsächliche gerichtliche Entscheidung über diese Urkunde" refs,
    order a.filed a.ruling refs,
    premise "Gerichtliche Entscheidung erklärt gerade den bezeichneten Hypothekenbrief für kraftlos"
      a.rulingActuallyDeclaresTheCertificateVoid refs,
    a.effectiveAt.seen m.asOf "Rechtlich einschlägiges Wirksamwerden der Kraftloserklärung" refs,
    order a.ruling a.effectiveAt refs]
  [branch "1162-lost-letter-eligible-for-annulment-proceeding" [lostLetterSource] d.paper
      "Der abhandengekommene Hypothekenbrief kann durch ein Aufgebotsverfahren für kraftlos erklärt werden."
      (.all [lost, stillGround]) d.incident,
   branch "1162-destroyed-letter-eligible-for-annulment-proceeding" [destroyedLetterSource] d.paper
      "Der vernichtete Hypothekenbrief kann durch ein Aufgebotsverfahren für kraftlos erklärt werden."
      (.all [ruined, stillGround]) d.incident,
   branch "1162-actual-effective-annulment-of-letter" refs d.paper
      "Der gerichtliche Ausspruch der Kraftlosigkeit gerade dieses Hypothekenbriefs ist wirksam geworden." declared a.effectiveAt]

structure SecuredPortion where
  id : String
  mortgage : MortgageRef
  nominal : Money
  constituted : Observation := .unknown
  establishedMortgagePositionApartFromClaim : Evidence := .unknown
  ordinaryPrincipalSecurity : Evidence := .unknown
  deriving Repr

def SecuredPortion.guard (s : SecuredPortion) (event : Observation) (refs : List String) : Guard :=
  let m := s.mortgage
  .all [m.guard, .check "Hypothekenposition und positiver bestimmter Haftungsbetrag sind zugeordnet"
      (!s.id.isEmpty && s.nominal.positive),
    s.constituted.seen m.asOf "Dingliche Bestellung ist rechtlich untersucht" refs,
    event.seen m.asOf "Maßgeblicher Zurechnungs- oder Haftungsvorgang liegt vor" refs,
    order s.constituted event refs,
    premise "Die bezeichnete dingliche Position erfüllt neben der Forderung die Bestellungs- und Zuordnungsvoraussetzungen"
      s.establishedMortgagePositionApartFromClaim refs,
    premise "Geprüft wird die Hypothekenposition zur Hauptforderung im bezeichneten Umfang"
      s.ordinaryPrincipalSecurity refs]

structure OwnerAllocation where
  portion : SecuredPortion
  owner : String
  assessment : Observation := .unknown
  actualOwnerAtAssessment : Evidence := .unknown
  deriving Repr

private def OwnerAllocation.guard (o : OwnerAllocation) (refs : List String) : Guard :=
  .all [o.portion.guard o.assessment refs,
    .check "Die bei diesem Vorgang als Eigentümer zu berücksichtigende Person ist bezeichnet" !o.owner.isEmpty,
    premise "Diese Person ist zum maßgeblichen Vorgang Eigentümer dieses Grundstücks" o.actualOwnerAtAssessment refs]

def unarisenClaimOwnerRule (o : OwnerAllocation) (neverAroseByAssessment : Evidence) : Branch String :=
  let refs := [neverAroseSource]
  branch "1163-owner-holds-hypothec-if-claim-never-arose" refs o.portion.id
    s!"Die Hypothekenposition für die bisher nicht entstandene Forderung steht dem festgestellten Eigentümer {o.owner} zu."
    (.all [o.guard refs,
      premise "Die konkret bezeichnete Forderung ist bis zur geprüften Zeitmarke nachweislich nicht entstanden"
        neverAroseByAssessment refs]) o.assessment

inductive HandoverHistory where
  | firstQualifiedHandover (event : Observation) (legallyCompleteForThisLetter : Evidence)
  | noQualifiedHandoverThrough (horizon : Moment) (definitelyNoQualifiedDelivery : Evidence)
  | unknown | disputed
  deriving Repr

structure BeforeDelivery where
  ownerPosition : OwnerAllocation
  letter : MortgageTransferAndLetterReliance.LetterForm := .unknown
  delivery : HandoverHistory := .unknown
  deriving Repr

def beforeDeliveryOwnerRule (f : BeforeDelivery) : Branch String :=
  let o := f.ownerPosition
  let m := o.portion.mortgage
  let refs := [untilDeliverySource]
  let permitted : Evidence := match f.letter with
    | .letter .. => .yes
    | .book .yes => .no
    | .book .disputed | .disputed => .disputed
    | _ => .unknown
  let notDelivered := useObserved o.assessment refs "Zeitbezug zur qualifizierten Briefübergabe" fun when =>
    match f.delivery with
    | .noQualifiedHandoverThrough through proof =>
      if when.noLaterThan through && through.noLaterThan m.asOf then
        optionalGround "Keine gesetzlich erhebliche Übergabe oder Ersatzhandlung bis zur maßgeblichen Zeitmarke" proof refs
      else gap "Erhebung über Übergabehandlungen deckt den geprüften Zeitraum nicht vollständig ab" refs
    | .firstQualifiedHandover first valid =>
      let qualifies := Guard.all [first.seen m.asOf "Erste rechtlich wirksame Übergabe oder Ersatzhandlung ist erfolgt" refs,
        optionalGround "Die Übergabe ist für diesen Brief und an den richtigen Gläubiger rechtlich wirksam" valid refs]
      if qualifies.established then
        .all [qualifies, useObserved first refs "Zeitpunkt der rechtlich vollständigen Übergabe an den Gläubiger" fun delivered =>
          .check "Geprüfter Eigentümerstand liegt vor der ersten rechtlich wirksamen Übergabe" (!delivered.noLaterThan when)]
      else if qualifies.premises.any (·.evidence == .disputed) then premise "Zeit und Wirksamkeit der Briefübergabe sind streitig" .disputed refs
      else gap "Die erste rechtlich wirksame Übergabe ist zeitlich noch festzustellen" refs
    | .unknown => gap "Erste einschlägige Übergabe oder rechtlich gleichgestellte Handlung" refs
    | .disputed => premise "Übergabe dieses Briefs an den Gläubiger ist streitig" .disputed refs
  branch "1163-owner-holds-letter-hypothec-before-qualified-delivery" refs o.portion.id
    s!"Vor der belegten Übergabe des Briefs oder ihrem gesetzlich geregelten Ersatz steht die Hypothekenposition dem Eigentümer {o.owner} zu."
    (.all [o.guard refs, premise "Die Erteilung des Hypothekenbriefs ist nicht ausgeschlossen" permitted refs, notDelivered]) o.assessment

structure OrdinaryExtinction where
  ownerPosition : OwnerAllocation
  amountExtinguished : Money
  sameClaimActuallyExtinguished : Evidence := .unknown
  noOtherwiseApplicableDebtorRecourse : Evidence := .unknown
  deriving Repr

def ordinaryExtinctionOwnerRule (f : OrdinaryExtinction) : Branch String :=
  let o := f.ownerPosition
  let refs := [extinguishmentSource]
  branch "1163-owner-acquires-the-extinguished-claim-slice" refs o.portion.id
    s!"Im Umfang von {f.amountExtinguished.units} {f.amountExtinguished.currencyUnit} der erloschenen Forderung erwirbt {o.owner} die zugeordnete Hypothekenposition."
    (.all [o.guard refs,
      .check "Erloschener, positiver Forderungsbetrag ist der Hypothekenposition im passenden Umfang zugeordnet"
        (f.amountExtinguished.positive && f.amountExtinguished.currencyUnit == o.portion.nominal.currencyUnit &&
         f.amountExtinguished.units ≤ o.portion.nominal.units),
      premise "Gerade die gesicherte Forderung ist im ausgewiesenen Ausschnitt erloschen" f.sameClaimActuallyExtinguished refs,
      premise "Der Umfang ist nicht aufgrund eines einschlägigen Ersatzanspruchs dem persönlichen Schuldner aus § 1164 zuzuordnen"
        f.noOtherwiseApplicableDebtorRecourse refs]) o.assessment

structure DebtorPosition where
  portion : SecuredPortion
  owner : String
  debtor : String
  creditor : String
  atEvent : Observation := .unknown
  actualOwnersIdentity : Evidence := .unknown
  actualPersonalDebtorsIdentity : Evidence := .unknown
  actualCreditorsIdentity : Evidence := .unknown
  mortgageHeldHereBeforeEvent : Evidence := .unknown
  deriving Repr

def DebtorPosition.guard (p : DebtorPosition) (refs : List String) : Guard :=
  .all [p.portion.guard p.atEvent refs,
    .check "Persönlicher Schuldner, Gläubiger und Eigentümer des belasteten Grundstücks sind bezeichnet"
      (!p.debtor.isEmpty && !p.owner.isEmpty && !p.creditor.isEmpty && p.debtor != p.creditor),
    premise "Bezeichnete Person ist beim zugeordneten Vorgang tatsächlich Eigentümer" p.actualOwnersIdentity refs,
    premise "Bezeichnete Person war unmittelbar vor dem Vorgang tatsächlich persönlicher Schuldner" p.actualPersonalDebtorsIdentity refs,
    premise "Der Bezeichnete war vor dem Vorgang Gläubiger der Forderung und Hypothekenposition" p.actualCreditorsIdentity refs,
    premise "Die konkrete Haftungsposition bestand für genau diese Forderung unmittelbar vor dem Vorgang"
      p.mortgageHeldHereBeforeEvent refs]

inductive RegressOpponent where
  | owner (person : String)
  | predecessorOfOwner (person : String) (legallyRelevantPredecessor : Evidence)
  | unknown | disputed
  deriving Repr

structure RegressClaim where
  id : String
  mortgage : String
  land : String
  securedClaim : String
  entitledDebtor : String
  defendant : RegressOpponent
  amount : Money
  enforceableForThisSatisfaction : Evidence := .unknown
  deriving Repr

inductive RegressPosition where
  | eligible (right : RegressClaim)
  | none (ruledOutAfterReview : Evidence)
  | unknown | disputed
  deriving Repr

private def RegressClaim.guard (r : RegressClaim) (p : DebtorPosition) (refs : List String) : Guard :=
  let m := p.portion.mortgage
  let against := match r.defendant with
    | .owner name => .check "Ersatzanspruch richtet sich gegen den tatsächlich zugeordneten Eigentümer" (name == p.owner && name != p.debtor)
    | .predecessorOfOwner name eligible => .all [
        .check "Ein vom Schuldner und derzeitigen Eigentümer verschiedener Rechtsvorgänger ist bezeichnet"
          (!name.isEmpty && name != p.owner && name != p.debtor),
        premise "Verpflichtete Person ist Rechtsvorgänger gerade dieses Eigentümers hinsichtlich des Grundstücks" eligible refs]
    | .unknown => gap "Schuldner des zu prüfenden Ersatzanspruchs" refs
    | .disputed => premise "Rechtlich einschlägiger Ersatzschuldner ist streitig" .disputed refs
  .all [.check "Rechtsgrund des Ersatzanspruchs betrifft den richtigen persönlichen Schuldner, dieselbe Forderung und Hypothek"
      (!r.id.isEmpty && r.mortgage == m.id && r.land == m.land.id && r.securedClaim == m.securedClaim && r.entitledDebtor == p.debtor),
    .check "Ersatzanspruch ist beziffert und hat eine mit der Haftungsposition übereinstimmende Geldeinheit"
      (r.amount.positive && r.amount.currencyUnit == p.portion.nominal.currencyUnit),
    against,
    premise "Gerade bei der bezeichneten Befriedigung kann der Schuldner im angegebenen Umfang Ersatz verlangen"
      r.enforceableForThisSatisfaction refs]

private def RegressPosition.checked (r : RegressPosition) (p : DebtorPosition) (refs : List String) : Guard :=
  match r with
  | .eligible claim => claim.guard p refs
  | .none checked => optionalGround "Ersatzanspruch gegen Eigentümer und rechtlich einschlägige Rechtsvorgänger ausdrücklich ausgeschlossen"
      checked refs
  | .unknown => gap "Berechtigung und Umfang eines Ersatzanspruchs des persönlichen Schuldners" refs
  | .disputed => premise "Berechtigung oder Umfang des Ersatzanspruchs ist streitig" .disputed refs

private def RegressPosition.amount? : RegressPosition → Option Nat
  | .eligible r => some r.amount.units
  | .none _ => some 0
  | _ => Option.none

inductive DebtorSatisfactionKind where
  | satisfaction (lawfullySatisfiesThisCreditor : Evidence)
  | merger (person : String) (claimAndDebtLegallyUnited : Evidence)
  | unknown | disputed
  deriving Repr

structure DebtorSatisfaction where
  id : String
  mortgage : String
  land : String
  claim : String
  actor : String
  before : DebtorPosition
  amountSatisfied : Money
  method : DebtorSatisfactionKind := .unknown
  claimExtinguishedForThisAmount : Evidence := .unknown
  deriving Repr

private def DebtorSatisfaction.methodGuard (s : DebtorSatisfaction) : Guard :=
  match s.method with
  | .satisfaction paid => .all [
      .check "Befriedigende Person ist gerade der vor diesem Vorgang persönlich haftende Schuldner" (s.actor == s.before.debtor),
      premise "Der persönliche Schuldner hat den Gläubiger in diesem Umfang wirksam befriedigt"
        paid [recourseTransferSource]]
  | .merger person valid => .all [
      .check "Die bezeichnete Person vereinigt die Forderung und eigene persönliche Schuld"
        (!person.isEmpty && person == s.actor),
      premise "Die gleiche Forderung und Schuld haben sich rechtlich zugeordnet in dieser Person vereinigt" valid [mergerSource]]
  | .unknown => gap "Ob Befriedigung oder gleichgestellte Vereinigung von Forderung und Schuld vorliegt" [recourseTransferSource, mergerSource]
  | .disputed => premise "Befriedigung oder gleichgestellte Vereinigung in derselben Person ist streitig" .disputed [recourseTransferSource, mergerSource]

def DebtorSatisfaction.guard (s : DebtorSatisfaction) : Guard :=
  let p := s.before
  let m := p.portion.mortgage
  let refs := [recourseTransferSource, mergerSource]
  .all [p.guard refs,
    .check "Befriedigungsvorgang betrifft die gleiche Forderung, dasselbe Grundstück und genau den persönlichen Schuldner"
      (!s.id.isEmpty && !s.actor.isEmpty && s.claim == m.securedClaim && s.mortgage == m.id && s.land == m.land.id),
    .check "Befriedigter positiver Teil liegt innerhalb des belegt haftenden Betrags und hat dieselbe Geldeinheit"
      (s.amountSatisfied.positive && s.amountSatisfied.currencyUnit == p.portion.nominal.currencyUnit &&
        s.amountSatisfied.units ≤ p.portion.nominal.units), s.methodGuard]

/-- § 1164 erhält den Teil mit Ersatzanspruch für den Schuldner.
    § 1163 Abs. 1 Satz 2 erfasst bei Erlöschen den verbleibenden Teil. -/
def debtorPortion (satisfied regress : Nat) : Nat := min satisfied regress

def ownerPortion (satisfied regress : Nat) : Nat := satisfied - debtorPortion satisfied regress

theorem allottedPortionsSumToSatisfiedAmount (satisfied regress : Nat) :
    ownerPortion satisfied regress + debtorPortion satisfied regress = satisfied := by
  exact Nat.sub_add_cancel (Nat.min_le_left satisfied regress)

def satisfactionAllocationRules (s : DebtorSatisfaction) (r : RegressPosition) : List (Branch String) :=
  let p := s.before
  let refs := [recourseTransferSource, extinguishmentSource]
  let payment := s.amountSatisfied.units
  let debtor := (r.amount?).map (debtorPortion payment)
  let owner := (r.amount?).map (ownerPortion payment)
  let quantities := Guard.all [s.guard, r.checked { p with debtor := s.actor } refs]
  let extinguished := premise "Der betrachtete Forderungsausschnitt ist im Umfang der Befriedigung oder gleichgestellten Vereinigung erloschen"
    s.claimExtinguishedForThisAmount refs
  let amountGate (amount : Option Nat) (text : String) : Guard :=
    match amount with | some number => .check text (0 < number) | none => gap text refs
  let describe (amount : Option Nat) : String := match amount with
    | some number => s!"{number} {s.amountSatisfied.currencyUnit}"
    | none => "noch zu bestimmender Umfang"
  [branch "1164-merger-has-the-same-effect-as-creditor-satisfaction" [mergerSource] s.id
      "Die zugeordnete Vereinigung von Forderung und persönlicher Schuld steht für § 1164 der Befriedigung des Gläubigers gleich."
      (.all [s.guard, match s.method with | .merger .. => .top | _ => .bottom]) p.atEvent,
   branch "1164-personal-debtor-acquires-the-supported-recourse-portion" [recourseTransferSource] p.portion.id
      s!"Die Hypothekenposition geht im gesetzlich begrenzten Ersatzumfang ({describe debtor}) auf den Schuldner {s.actor} über."
      (.all [quantities, amountGate debtor "Es besteht ein positiver Hypothekenanteil zum Ersatz des persönlichen Schuldners"]) p.atEvent,
   branch "1163-owner-acquires-the-remaining-extinguished-portion-after-1164" [extinguishmentSource, recourseTransferSource] p.portion.id
      s!"Der nach Forderungserlöschen und dem Ersatzübergang verbleibende befriedigte Anteil ({describe owner}) geht auf den Eigentümer {p.owner} über."
      (.all [quantities, extinguished, amountGate owner "Ein erloschener Hypothekenanteil verbleibt für den Eigentümer"]) p.atEvent,
   branch "1164-owners-transferred-part-must-not-prejudice-debtors-part" [debtorPrioritySource] p.portion.id
      "Der Eigentümer kann den auf ihn übergegangenen Restanteil nicht zum Nachteil des Hypothekenanteils des persönlichen Schuldners geltend machen."
      (.all [quantities, extinguished,
        .check "Eigentümer und erwerbender Schuldner sind im konkreten Rangschutzfall zwei verschiedene Personen" (p.owner != s.actor),
        amountGate debtor "Ersatz umfasst einen positiven Teil", amountGate owner "Ersatz erfasst nur einen Teil des weggefallenen Haftungsumfangs"]) p.atEvent]

inductive CreditorDispositionKind where
  | waiver
  | cancellation1183
  | grantPriority (preferencedRight : String)
  | other | unknown | disputed
  deriving Repr

structure CreditorDisposition where
  id : String
  mortgage : String
  land : String
  claim : String
  creditor : String
  event : Observation := .unknown
  kind : CreditorDispositionKind := .unknown
  legallyEffectiveInThisScope : Evidence := .unknown
  deriving Repr

structure CounterfactualRecovery where
  disposition : String
  prospectiveSatisfaction : Money
  personalDebtorCouldSatisfy : Evidence := .unknown
  rightToReplacement : RegressPosition := .unknown
  recoverableWithoutDisposition : Money
  recoverableDespiteDisposition : Money
  bothAmountsLegallyEstablished : Evidence := .unknown
  differenceIsDueToDisposition : Evidence := .unknown
  deriving Repr

def CounterfactualRecovery.lossUnits (d : CounterfactualRecovery) : Nat :=
  d.recoverableWithoutDisposition.units - d.recoverableDespiteDisposition.units

private def CounterfactualRecovery.valueGuard (q : CounterfactualRecovery) (s : DebtorPosition)
    (refs : List String) : Guard :=
  let observed := optionalGround "Die realisierbaren Beträge mit und ohne die Verfügung sind gegenständlich und rechtlich festgestellt"
    q.bothAmountsLegallyEstablished refs
  if observed.established then
    match q.rightToReplacement.amount? with
    | some rg =>
      let maxPortion := debtorPortion q.prospectiveSatisfaction.units rg
      .all [observed, .check "Beide hypothetischen Erlöse haben die Geldeinheit der bezeichneten Hypothekenposition"
          (q.recoverableWithoutDisposition.currencyUnit == s.portion.nominal.currencyUnit &&
            q.recoverableDespiteDisposition.currencyUnit == s.portion.nominal.currencyUnit),
        premise "Realisierung mit der Verfügung übersteigt den gleichartig beurteilten Betrag ohne Verfügung nicht"
          (if q.recoverableDespiteDisposition.units ≤ q.recoverableWithoutDisposition.units then .yes else .disputed) refs,
        .check "Vorher realisierbarer Betrag überschreitet den gesetzlich übergehenden Ersatzumfang nicht"
          (q.recoverableWithoutDisposition.units ≤ maxPortion),
        .check "Ein positiver Ersatzbetrag fällt wegen dieser Verfügung aus" (0 < q.lossUnits)]
    | none => gap "Betrag des hypothetischen gesetzlichen Ersatzübergangs ist offen" refs
  else observed

def dispositionReleaseRules (s : DebtorPosition) (d : CreditorDisposition) (q : CounterfactualRecovery) : List (Branch String) :=
  let m := s.portion.mortgage
  let refs := [waiverReleaseSource, cancellationReleaseSource, priorityReleaseSource, recourseTransferSource]
  let base := Guard.all [s.guard refs,
    .check "Die wirksame Verfügung und der kontrafaktische Vergleich betreffen dieselbe Hypothek, denselben Gläubiger und dieselbe Forderung"
      (!d.id.isEmpty && d.mortgage == m.id && d.land == m.land.id && d.claim == m.securedClaim &&
        d.creditor == s.creditor && d.id == q.disposition),
    d.event.seen m.asOf "Verzicht, Aufhebung oder Vorrangeinräumung ist tatsächlich erfolgt" refs,
    order d.event s.atEvent refs, order s.atEvent d.event refs,
    premise "Gerade diese Verfügung ist im geprüften Umfang rechtlich wirksam" d.legallyEffectiveInThisScope refs,
    .check "Hypothetische Befriedigung des Gläubigers liegt im zugeordneten Betrag"
      (q.prospectiveSatisfaction.positive && q.prospectiveSatisfaction.currencyUnit == s.portion.nominal.currencyUnit &&
        q.prospectiveSatisfaction.units ≤ s.portion.nominal.units),
    premise "Im geprüften Gegenverlauf hätte der persönliche Schuldner den Gläubiger im bezeichneten Umfang befriedigen können"
      q.personalDebtorCouldSatisfy refs,
    q.rightToReplacement.checked s refs,
    q.valueGuard s refs,
    premise "Der bezifferte Ausfall des Ersatzes folgt gerade aus der bezeichneten Verfügung"
      q.differenceIsDueToDisposition refs]
  let step (choose : CreditorDispositionKind → Guard) : Guard := match d.kind with
    | .unknown => gap "Rechtlich einschlägige Verfügungsart ist offen" refs
    | .disputed => premise "Rechtlich einschlägige Verfügungsart ist streitig" .disputed refs
    | legalKind => choose legalKind
  let outcome := s!"Der persönliche Schuldner {s.debtor} wird in Höhe von {q.lossUnits} {s.portion.nominal.currencyUnit} des durch die Verfügung verlorenen Ersatzes von der persönlichen Schuld frei."
  [branch "1165-debtor-released-to-extent-waiver-impairs-recourse" [waiverReleaseSource] m.securedClaim outcome
      (.all [base, step fun | .waiver => .top | _ => .bottom]) d.event,
   branch "1165-debtor-released-to-extent-cancellation-impairs-recourse" [cancellationReleaseSource] m.securedClaim outcome
      (.all [base, step fun | .cancellation1183 => .top | _ => .bottom]) d.event,
   branch "1165-debtor-released-to-extent-priority-grant-impairs-recourse" [priorityReleaseSource] m.securedClaim outcome
      (.all [base, step fun
        | .grantPriority id => .check "Das andere, bevorzugte Recht ist eigenständig bezeichnet" (!id.isEmpty && id != m.id)
        | _ => .bottom]) d.event]

inductive ExecutionKind where
  | forcedAuction | otherExecution | unknown | disputed
  deriving BEq, Repr

structure AuctionCase where
  id : String
  debtorPosition : DebtorPosition
  mortgage : String
  land : String
  creditor : String
  process : ExecutionKind := .unknown
  pursued : Observation := .unknown
  proceedingActuallyOperative : Evidence := .unknown
  recoveryFromOwnerIfSatisfied : RegressPosition := .unknown
  noticeImpracticable : Evidence := .unknown
  deriving Repr

def AuctionCase.guard (a : AuctionCase) : Guard :=
  let p := a.debtorPosition
  let m := p.portion.mortgage
  let refs := [refusalSource, impracticabilitySource]
  let againstOwner := match a.recoveryFromOwnerIfSatisfied with
    | .eligible r =>
      let who := match r.defendant with
        | .owner _ => Guard.top
        | .predecessorOfOwner .. => .bottom
        | .unknown => gap "Ersatzanspruch gerade gegen den gegenwärtigen Eigentümer" refs
        | .disputed => premise "Ersatzschuldner im Sinne des § 1166 ist streitig" .disputed refs
      .all [r.guard p refs, who]
    | .none checked => .deny (optionalGround "Ein Ersatzanspruch gegen den Eigentümer ist ausdrücklich ausgeschlossen" checked refs)
    | .unknown => gap "Eigener Ersatzanspruch bei Befriedigung gerade gegen den Grundstückseigentümer" refs
    | .disputed => premise "Ersatzberechtigung gegen den Grundstückseigentümer ist streitig" .disputed refs
  let forced := match a.process with
    | .forcedAuction => .top
    | .otherExecution => .bottom
    | .unknown => gap "Zwangsversteigerung von sonstiger Vollstreckung abgrenzen" refs
    | .disputed => premise "Einordnung als Zwangsversteigerung ist streitig" .disputed refs
  .all [p.guard refs,
    .check "Gläubiger betreibt das zugeordnete Verfahren aus genau dieser Hypothek in dasselbe Grundstück"
      (!a.id.isEmpty && a.mortgage == m.id && a.land == m.land.id && a.creditor == p.creditor),
    a.pursued.seen m.asOf "Zwangsversteigerung durch den bezeichneten Gläubiger wird tatsächlich betrieben" refs,
    order a.pursued p.atEvent refs, order p.atEvent a.pursued refs,
    premise "Das bezeichnete Zwangsversteigerungsverfahren ist im konkreten Vorgang rechtlich einschlägig" a.proceedingActuallyOperative refs,
    forced, againstOwner]

structure AuctionNotification where
  proceeding : String
  land : String
  fromCreditor : String
  toPersonalDebtor : String
  reachedDebtor : Observation := .unknown
  adequatelyIdentifiesThisProceeding : Evidence := .unknown
  timelyUnder1166 : Evidence := .unknown
  deriving Repr

structure NotificationLedger where
  inspectedProceeding : String
  records : List AuctionNotification := []
  auditedThrough : Observation := .unknown
  allRelevantNotificationsReviewed : Evidence := .unknown
  deriving Repr

structure AuctionDamage where
  proceeding : String
  mortgage : String
  land : String
  claim : String
  debtor : String
  outcome : Observation := .unknown
  auctionActuallyEndedWithShortfall : Evidence := .unknown
  shownShortfall : Money
  damageDueToOmission : Money
  amountOfDamageAttributedToOmission : Evidence := .unknown
  remainingDemandConcernsThisShortfall : Evidence := .unknown
  deriving Repr

private def AuctionNotification.qualifies (n : AuctionNotification) (a : AuctionCase) (endTime : Moment) : Guard :=
  let refs := [refusalSource]
  .all [.check "Benachrichtigung gehört zum gleichen Verfahren und ging vom Gläubiger an den persönlichen Schuldner"
      (n.proceeding == a.id && n.land == a.land && n.fromCreditor == a.creditor &&
        n.toPersonalDebtor == a.debtorPosition.debtor),
    n.reachedDebtor.seen endTime "Bezeichnete Benachrichtigung wurde rechtzeitig tatsächlich bekannt" refs,
    premise "Mitteilung betrifft hinreichend bestimmt diese konkrete Zwangsversteigerung" n.adequatelyIdentifiesThisProceeding refs,
    premise "Mitteilung ist nach dem maßgeblichen rechtlichen Maßstab unverzüglich erfolgt" n.timelyUnder1166 refs]

private def NotificationLedger.noPromptNotification (n : NotificationLedger) (a : AuctionCase) (d : AuctionDamage) : Guard :=
  let refs := [refusalSource]
  useObserved d.outcome refs "Bewertung des unterbliebenen Hinweises bis zum Versteigerungsergebnis" fun endTime =>
    let fallback := match n.auditedThrough.when? with
      | some horizon =>
        if n.inspectedProceeding == a.id && endTime.noLaterThan horizon && horizon.noLaterThan a.debtorPosition.portion.mortgage.asOf then
          premise "Weitere rechtlich erhebliche rechtzeitige Benachrichtigung"
            (match n.allRelevantNotificationsReviewed with | .yes => .no | .disputed => .disputed | _ => .unknown) refs
        else gap "Benachrichtigungsakte deckt nicht das genaue Verfahren bis zum maßgeblichen Zeitpunkt ab" refs
      | none => match n.auditedThrough with
        | .disputed => premise "Zeitliche Reichweite der Benachrichtigungserhebung ist streitig" .disputed refs
        | _ => gap "Zeitliche Reichweite der Benachrichtigungserhebung ist ungeklärt" refs
    .deny (.any (fallback :: n.records.map (fun entry => entry.qualifies a endTime)))

def AuctionDamage.refusableUnits (d : AuctionDamage) : Nat := min d.shownShortfall.units d.damageDueToOmission.units

def auctionNotificationRules (a : AuctionCase) (notifications : NotificationLedger) (d : AuctionDamage) : List (Branch String) :=
  let p := a.debtorPosition
  let m := p.portion.mortgage
  let reasons := [refusalSource, impracticabilitySource]
  let excuse := premise "Die unverzügliche Benachrichtigung war im konkreten Verfahren rechtlich untunlich"
    a.noticeImpracticable [impracticabilitySource]
  let refusal := Guard.all [a.guard, .deny excuse,
    .check "Ausfall und geltend gemachter Schaden sind dem identischen Verfahren, der Forderung und dem persönlichen Schuldner zugeordnet"
      (d.proceeding == a.id && d.mortgage == m.id && d.land == m.land.id && d.claim == m.securedClaim &&
        d.debtor == p.debtor),
    d.outcome.seen m.asOf "Ein tatsächliches Versteigerungsergebnis liegt vor" reasons,
    order a.pursued d.outcome reasons,
    premise "Aus der tatsächlich betriebenen Versteigerung ist der bezeichnete Ausfall eingetreten"
      d.auctionActuallyEndedWithShortfall reasons,
    premise "Gerade dieser Gläubiger verlangt in der persönlichen Beziehung noch Befriedigung wegen dieses Ausfalls"
      d.remainingDemandConcernsThisShortfall reasons,
    notifications.noPromptNotification a d,
    premise "Der bezeichnete positive Schadensbetrag ist kausal auf das Unterlassen der unverzüglichen Benachrichtigung zurückzuführen"
      d.amountOfDamageAttributedToOmission reasons,
    .check "Ausfall und kausaler Schaden sind in derselben Geldeinheit wie die Forderung beziffert"
      (d.shownShortfall.currencyUnit == p.portion.nominal.currencyUnit &&
        d.damageDueToOmission.currencyUnit == p.portion.nominal.currencyUnit),
    .check "Kausaler Schaden und tatsächlich geltend gemachter Ausfall lassen einen positiven Verweigerungsbetrag zu"
      (0 < d.refusableUnits && d.shownShortfall.units ≤ p.portion.nominal.units)]
  [branch "1166-debtor-may-refuse-auction-shortfall-to-extent-of-notification-damage" [refusalSource] d.claim
      s!"Der persönliche Schuldner {p.debtor} kann die Befriedigung wegen des Versteigerungsausfalls in Höhe von {d.refusableUnits} {p.portion.nominal.currencyUnit} verweigern."
      refusal d.outcome,
   branch "1166-notice-may-be-omitted-if-impracticable" [impracticabilitySource] a.id
      "Der Gläubiger darf die unverzügliche Benachrichtigung über die konkrete Zwangsversteigerung wegen belegter Untunlichkeit unterlassen."
      (.all [a.guard, excuse]) a.pursued]

private def has (rules : List (Branch String)) (id : String) : Bool :=
  rules.any fun b => b.id == id && b.supported
private def refuted (rules : List (Branch String)) (id : String) : Bool :=
  rules.any fun b => b.id == id && b.guard.established false
private def openBy (rules : List (Branch String)) (id : String) : Bool :=
  rules.any fun b => b.id == id && !b.supported && !(b.guard.established false)
private def eventFor (rules : List (Branch String)) (id : String) : Option Tick :=
  ((rules.find? (·.id == id)).filter Branch.supported).bind (·.eventAt)

private def day (month : Std.Time.Month.Ordinal) (date : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 month date, 0⟩
private def happened (month : Std.Time.Month.Ordinal) (date : Std.Time.Day.Ordinal) : Observation := .occurred (day month date)
private def money (cents : Nat) : Money := ⟨cents, "EUR-Cent"⟩

private def m : MortgageRef := ⟨"Hypothek M", ⟨"Grundstück P", .land⟩, "Olga", "Gläubiger Gabriel",
  "Forderung F", .yes, day 11 15⟩
private def principal : ClaimSlice := ⟨m.securedClaim, m.id, m.land.id, m.securedClaim, .principal, happened 3 6, .yes, .yes⟩
private def arrears : ClaimSlice := { principal with id := "Zinsteil Z", kind := .interest, due := happened 4 25 }
private def loggedPersonalAct : HypothecAssertion := ⟨"Persönliches Verlangen V", m.id, m.land.id, principal.id, m.creditor, m.owner,
  .pursuit, happened 6 8, .yes, .yes, .no⟩
private def personalDemand : PersonalDemand := ⟨loggedPersonalAct, m.owner, .yes, .yes, .yes⟩
private def personalRegistry : MortgageDefensesAndDocumentRequirements.CreditorRegistration := ⟨m.id, m.land.id, m.creditor, day 6 8, .yes⟩
private def produceNothing : MortgageDefensesAndDocumentRequirements.PresentationHistory :=
  ⟨loggedPersonalAct.id, [], [], happened 6 10, .yes, .yes⟩
private def originalLetter : MortgageTransferAndLetterReliance.LetterForm := .letter "Brief B" (happened 1 4) .yes
private def noPersonalDocuments : DocumentReview := ⟨originalLetter, personalRegistry, produceNothing, ⟨day 6 8, .no⟩⟩
private def personalUnregistered : DocumentReview := { noPersonalDocuments with
  registry := { personalRegistry with enteredForThisHypothec := .no }
  production := { produceNothing with letters := [⟨"Brief B", m.id, loggedPersonalAct.id, m.creditor, m.owner, happened 6 8, .yes⟩] } }
private def personalTermination : PersonalDemand := { personalDemand with assertion := { loggedPersonalAct with kind := .termination } }
private def personalReminder : PersonalDemand := { personalDemand with assertion := { loggedPersonalAct with kind := .reminder } }
private def promptRejection : DocumentRejection := ⟨loggedPersonalAct.id, m.owner, m.creditor, happened 6 9,
  .letterNotProduced, .yes, .yes⟩

private def letterLost : InstrumentDossier := ⟨"Briefverlust A", m.id, m.land.id, "Brief B", "Grundbuchamt G", happened 1 4,
  happened 3 12, .yes, .lost .yes, .yes⟩
private def letterDestroyed : InstrumentDossier := { letterLost with kind := .destroyed .yes }
private def annulment : AnnulmentProceeding := ⟨"Aufgebot A", letterLost.id, m.id, letterLost.paper, "Amtsgericht G", m.creditor,
  happened 3 20, .yes, happened 5 1, happened 5 15, .yes⟩

private def portion : SecuredPortion := ⟨"Haftungsumfang P", m, money 10000, happened 1 3, .yes, .yes⟩
private def ownerBeforeDelivery : OwnerAllocation := ⟨portion, m.owner, happened 2 5, .yes⟩
private def beforeDelivery : BeforeDelivery := ⟨ownerBeforeDelivery, originalLetter, .firstQualifiedHandover (happened 3 5) .yes⟩
private def byExpiry : OrdinaryExtinction := ⟨{ ownerBeforeDelivery with assessment := happened 5 1 }, money 10000, .yes, .yes⟩

private def ownerAndDebtor : DebtorPosition := ⟨portion, m.owner, "Dieter", m.creditor, happened 5 12, .yes, .yes, .yes, .yes⟩
private def regress : RegressClaim := ⟨"Ersatzanspruch R", m.id, m.land.id, m.securedClaim, ownerAndDebtor.debtor,
  .owner m.owner, money 4000, .yes⟩
private def againstPredecessor : RegressClaim := { regress with defendant := .predecessorOfOwner "Voreigentümer Viktor" .yes }
private def payment : DebtorSatisfaction := ⟨"Befriedigung B", m.id, m.land.id, m.securedClaim, ownerAndDebtor.debtor, ownerAndDebtor,
  money 6000, .satisfaction .yes, .yes⟩
private def merger : DebtorSatisfaction := { payment with method := .merger ownerAndDebtor.debtor .yes }
private def mergerInFormerCreditor : DebtorSatisfaction := { payment with
  actor := ownerAndDebtor.creditor
  method := .merger ownerAndDebtor.creditor .yes }

private def waiver : CreditorDisposition := ⟨"Verfügung D", m.id, m.land.id, m.securedClaim, m.creditor, ownerAndDebtor.atEvent, .waiver, .yes⟩
private def lossOfRight : CounterfactualRecovery := ⟨waiver.id, money 8000, .yes, .eligible regress, money 3300, money 0, .yes, .yes⟩
private def rankDamage : CounterfactualRecovery := { lossOfRight with recoverableDespiteDisposition := money 1200 }

private def auction : AuctionCase := ⟨"Versteigerung V", { ownerAndDebtor with atEvent := happened 6 1 }, m.id, m.land.id, m.creditor,
  .forcedAuction, happened 6 1, .yes, .eligible regress, .no⟩
private def noNotice : NotificationLedger := ⟨auction.id, [], happened 7 1, .yes⟩
private def properNotification : AuctionNotification := ⟨auction.id, m.land.id, m.creditor, ownerAndDebtor.debtor, happened 6 2, .yes, .yes⟩
private def actualAuctionDamage : AuctionDamage := ⟨auction.id, m.id, m.land.id, m.securedClaim, ownerAndDebtor.debtor,
  happened 6 20, .yes, money 3700, money 2500, .yes, .yes⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
theorem personalDocumentExtensionNeedsIdentityAndKeepsSourceExceptions :
    has (personalPursuitDocumentRules personalDemand m principal noPersonalDocuments)
      "1161-owner-debtor-may-object-to-personal-claim-for-missing-letter" = true ∧
    refuted (MortgageDefensesAndDocumentRequirements.pursuitDocumentRules noPersonalDocuments m principal loggedPersonalAct)
      "1160-owner-may-object-to-pursuit-without-eligible-letter" = true ∧
    refuted (personalPursuitDocumentRules { personalDemand with debtor := ownerAndDebtor.debtor } m principal noPersonalDocuments)
      "1161-owner-debtor-may-object-to-personal-claim-for-missing-letter" = true ∧
    openBy (personalPursuitDocumentRules { personalDemand with actualPersonalDebtorAtAssertion := .unknown } m principal noPersonalDocuments)
      "1161-owner-debtor-may-object-to-personal-claim-for-missing-letter" = true ∧
    has (personalPursuitDocumentRules personalDemand m principal personalUnregistered)
      "1161-owner-debtor-may-object-to-personal-claim-for-missing-chain" = true ∧
    has (personalNoticeDocumentRules personalTermination m principal noPersonalDocuments promptRejection)
      "1161-owners-prompt-document-rejection-invalidates-personal-termination" = true ∧
    has (personalNoticeDocumentRules personalReminder m principal personalUnregistered
      { promptRejection with reason := .chainNotProduced }) "1161-owners-prompt-document-rejection-invalidates-personal-reminder" = true ∧
    has (personalPursuitDocumentRules { personalDemand with assertion := { loggedPersonalAct with slice := arrears.id } }
      m arrears { noPersonalDocuments with arrears := ⟨day 6 8, .yes⟩ }) "1161-1160-1159-exception-for-personal-claim" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2300000 in
theorem reportedLossAndActualAnnulmentAreDifferentLegalStages :
    has (annulmentRules m letterLost annulment) "1162-lost-letter-eligible-for-annulment-proceeding" = true ∧
    has (annulmentRules m letterDestroyed annulment) "1162-destroyed-letter-eligible-for-annulment-proceeding" = true ∧
    has (annulmentRules m letterLost annulment) "1162-actual-effective-annulment-of-letter" = true ∧
    eventFor (annulmentRules m letterLost annulment) "1162-actual-effective-annulment-of-letter" = (day 5 15).tick? ∧
    openBy (annulmentRules m letterLost { annulment with effectiveAt := .unknown }) "1162-actual-effective-annulment-of-letter" = true ∧
    refuted (annulmentRules m { letterLost with kind := .merelyNotPresented } annulment)
      "1162-lost-letter-eligible-for-annulment-proceeding" = true ∧
    refuted (annulmentRules m { letterLost with lossGroundLegallyContinues := .no } annulment)
      "1162-lost-letter-eligible-for-annulment-proceeding" = true ∧
    has (annulmentRules m { letterLost with lossGroundLegallyContinues := .no } annulment)
      "1162-actual-effective-annulment-of-letter" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2300000 in
theorem unarisenClaimExtinctionAndPendingDeliveryHaveSeparateAnchors :
    (unarisenClaimOwnerRule ownerBeforeDelivery .yes).supported = true ∧
    openBy [unarisenClaimOwnerRule ownerBeforeDelivery .unknown] "1163-owner-holds-hypothec-if-claim-never-arose" = true ∧
    (ordinaryExtinctionOwnerRule byExpiry).supported = true ∧
    openBy [ordinaryExtinctionOwnerRule { byExpiry with noOtherwiseApplicableDebtorRecourse := .unknown }]
      "1163-owner-acquires-the-extinguished-claim-slice" = true ∧
    (beforeDeliveryOwnerRule beforeDelivery).supported = true ∧
    (beforeDeliveryOwnerRule { beforeDelivery with
      ownerPosition := { ownerBeforeDelivery with assessment := happened 3 5 } }).guard.established false = true ∧
    openBy [beforeDeliveryOwnerRule { beforeDelivery with delivery := .unknown }]
      "1163-owner-holds-letter-hypothec-before-qualified-delivery" = true ∧
    (beforeDeliveryOwnerRule { beforeDelivery with letter := .book .yes }).guard.established false = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem debtorAndOwnerAcquireDifferentPartsAndMergerCanTriggerRecourse :
    has (satisfactionAllocationRules payment (.eligible regress)) "1164-personal-debtor-acquires-the-supported-recourse-portion" = true ∧
    has (satisfactionAllocationRules payment (.eligible regress)) "1163-owner-acquires-the-remaining-extinguished-portion-after-1164" = true ∧
    has (satisfactionAllocationRules payment (.eligible regress)) "1164-owners-transferred-part-must-not-prejudice-debtors-part" = true ∧
    has (satisfactionAllocationRules payment (.eligible againstPredecessor)) "1164-personal-debtor-acquires-the-supported-recourse-portion" = true ∧
    has (satisfactionAllocationRules merger (.eligible regress)) "1164-merger-has-the-same-effect-as-creditor-satisfaction" = true ∧
    has (satisfactionAllocationRules mergerInFormerCreditor (.eligible { regress with entitledDebtor := ownerAndDebtor.creditor }))
      "1164-personal-debtor-acquires-the-supported-recourse-portion" = true ∧
    refuted (satisfactionAllocationRules payment (.eligible { regress with amount := money 10000 }))
      "1163-owner-acquires-the-remaining-extinguished-portion-after-1164" = true ∧
    refuted (satisfactionAllocationRules payment (.none .yes))
      "1164-personal-debtor-acquires-the-supported-recourse-portion" = true ∧
    has (satisfactionAllocationRules payment (.none .yes))
      "1163-owner-acquires-the-remaining-extinguished-portion-after-1164" = true ∧
    openBy (satisfactionAllocationRules payment .unknown)
      "1163-owner-acquires-the-remaining-extinguished-portion-after-1164" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem releaseMeasuresOnlyLostRecoverableRecourse :
    has (dispositionReleaseRules ownerAndDebtor waiver lossOfRight) "1165-debtor-released-to-extent-waiver-impairs-recourse" = true ∧
    has (dispositionReleaseRules ownerAndDebtor { waiver with kind := .cancellation1183 } lossOfRight)
      "1165-debtor-released-to-extent-cancellation-impairs-recourse" = true ∧
    has (dispositionReleaseRules ownerAndDebtor { waiver with kind := .grantPriority "Niederrangiges Recht N" } rankDamage)
      "1165-debtor-released-to-extent-priority-grant-impairs-recourse" = true ∧
    rankDamage.lossUnits = 2100 ∧
    refuted (dispositionReleaseRules ownerAndDebtor { waiver with kind := .grantPriority "Niederrangiges Recht N" }
      { rankDamage with recoverableDespiteDisposition := rankDamage.recoverableWithoutDisposition })
      "1165-debtor-released-to-extent-priority-grant-impairs-recourse" = true ∧
    refuted (dispositionReleaseRules ownerAndDebtor { waiver with legallyEffectiveInThisScope := .no } lossOfRight)
      "1165-debtor-released-to-extent-waiver-impairs-recourse" = true ∧
    openBy (dispositionReleaseRules ownerAndDebtor waiver { lossOfRight with bothAmountsLegallyEstablished := .unknown })
      "1165-debtor-released-to-extent-waiver-impairs-recourse" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem auctionShortfallDefenseRequiresOwnerRecourseAndUnexcusedNotificationOmission :
    has (auctionNotificationRules auction noNotice actualAuctionDamage) "1166-debtor-may-refuse-auction-shortfall-to-extent-of-notification-damage" = true ∧
    actualAuctionDamage.refusableUnits = 2500 ∧
    refuted (auctionNotificationRules auction { noNotice with records := [properNotification] } actualAuctionDamage)
      "1166-debtor-may-refuse-auction-shortfall-to-extent-of-notification-damage" = true ∧
    refuted (auctionNotificationRules { auction with recoveryFromOwnerIfSatisfied := .eligible againstPredecessor } noNotice actualAuctionDamage)
      "1166-debtor-may-refuse-auction-shortfall-to-extent-of-notification-damage" = true ∧
    refuted (auctionNotificationRules { auction with noticeImpracticable := .yes } noNotice actualAuctionDamage)
      "1166-debtor-may-refuse-auction-shortfall-to-extent-of-notification-damage" = true ∧
    has (auctionNotificationRules { auction with noticeImpracticable := .yes } noNotice { actualAuctionDamage with outcome := .unknown })
      "1166-notice-may-be-omitted-if-impracticable" = true ∧
    refuted (auctionNotificationRules auction noNotice { actualAuctionDamage with amountOfDamageAttributedToOmission := .no })
      "1166-debtor-may-refuse-auction-shortfall-to-extent-of-notification-damage" = true ∧
    openBy (auctionNotificationRules auction { noNotice with allRelevantNotificationsReviewed := .no } actualAuctionDamage)
      "1166-debtor-may-refuse-auction-shortfall-to-extent-of-notification-damage" = true := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  { id := "HI-" ++ id, description, findings, asOf := m.asOf.tick? }

def package : Package where
  id := "mortgage-owner-and-debtor-protection"
  title := "Persönliche Forderung, Eigentümerzuordnung und Schutz des persönlichen Schuldners (§§ 1161–1166 BGB)"
  cases := [
    demo "1161-PERSONAL-CLAIM-AGAINST-OWNER-DEBTOR" "Der Gläubiger verlangt allein Zahlung der persönlichen Forderung gegenüber Olga. Sie ist im genau geprüften Vorgang zugleich Grundstückseigentümerin und persönliche Schuldnerin. Der Brief wird nach abgeschlossener Erhebung nicht vorgelegt."
      (personalPursuitDocumentRules personalDemand m principal noPersonalDocuments),
    demo "1161-PERSONAL-CLAIM-AGAINST-DIFFERENT-DEBTOR" "Dieter ist persönlicher Schuldner und Olga Eigentümerin. Die Rollenidentität ist ausdrücklich ausgeschlossen."
      (personalPursuitDocumentRules { personalDemand with debtor := ownerAndDebtor.debtor } m principal noPersonalDocuments),
    demo "1161-PERSONAL-DEBTOR-CAPACITY-OPEN" "Olga ist Eigentümerin und erhält das Verlangen. Ihre persönliche Schuldnerstellung für diese Forderung bleibt ungeklärt."
      (personalPursuitDocumentRules { personalDemand with actualPersonalDebtorAtAssertion := .unknown } m principal noPersonalDocuments),
    demo "1161-UNREGISTERED-CLAIMANT-WITHOUT-LEGITIMATION-DOCUMENTS" "Die persönliche Forderung wird gegenüber der persönlich haftenden Eigentümerin geltend gemacht. Der konkret nicht eingetragene Gläubiger legt den Brief vor. Die erforderliche Urkundenkette fehlt."
      (personalPursuitDocumentRules personalDemand m principal personalUnregistered),
    demo "1161-PERSONAL-CLAIM-TERMINATION-PROMPTLY-REJECTED" "Olga weist die auf ihre persönliche Schuld bezogene Kündigung des Gläubigers wegen fehlenden Hypothekenbriefs unverzüglich zurück. Sie ist zu diesem Zeitpunkt Eigentümerin."
      (personalNoticeDocumentRules personalTermination m principal noPersonalDocuments promptRejection),
    demo "1161-PERSONAL-CLAIM-REMINDER-PROMPTLY-REJECTED" "Die persönlich haftende Eigentümerin weist die Mahnung des nicht eingetragenen Gläubigers wegen der fehlenden erforderlichen Urkundenreihe unverzüglich zurück."
      (personalNoticeDocumentRules personalReminder m principal personalUnregistered { promptRejection with reason := .chainNotProduced }),
    demo "1161-PERSONAL-CLAIM-REMINDER-REFUSAL-OPEN" "Der konkret notwendige Brief fehlt. Ob die persönlich haftende Eigentümerin die Mahnung wirksam aus diesem Grund zurückgewiesen hat, ist nicht dokumentiert."
      (personalNoticeDocumentRules personalReminder m principal noPersonalDocuments { promptRejection with event := .unknown }),
    demo "1161-1159-EXCEPTION-CLAIM-FOR-ARREARS" "Der persönlich haftenden Eigentümerin wird ausschließlich der als rückständig belegte Zinsanspruch entgegengehalten."
      (personalPursuitDocumentRules { personalDemand with assertion := { loggedPersonalAct with slice := arrears.id } }
        m arrears { noPersonalDocuments with arrears := ⟨day 6 8, .yes⟩ }),
    demo "1162-LOST-LETTER-ELIGIBLE" "Der Originalbrief für Hypothek M ist nachweislich abhandengekommen. Eine wirksame gerichtliche Entscheidung ist noch nicht ergangen."
      (annulmentRules m letterLost { annulment with ruling := .absent, effectiveAt := .absent }),
    demo "1162-DESTROYED-LETTER-ELIGIBLE" "Der für Hypothek M ausgestellte Originalbrief wurde nachweislich vernichtet. Die Voraussetzungen einer tatsächlichen Entscheidung werden separat geprüft."
      (annulmentRules m letterDestroyed annulment),
    demo "1162-REQUEST-AND-ACTUAL-RULING-AND-EFFECT" "Das zuständige Gericht entscheidet im einschlägigen Aufgebotsverfahren, gerade diesen Brief kraftlos zu erklären. Der Zeitpunkt des Wirksamwerdens ist rechtlich belegt."
      (annulmentRules m letterLost annulment),
    demo "1162-MISSING-AT-PRESENTATION-ALONE" "Der Brief wurde bei einem einzelnen Vorgang nicht vorgelegt. Abhandenkommen oder Vernichtung ist für diesen Fall ausdrücklich ausgeschlossen."
      (annulmentRules m { letterLost with kind := .merelyNotPresented } annulment),
    demo "1162-RULING-IS-NOT-YET-EFFECTIVE" "Die konkrete gerichtliche Entscheidung liegt vor. Wann die Kraftloserklärung wirksam wurde, ist ungeklärt."
      (annulmentRules m letterLost { annulment with effectiveAt := .unknown }),
    demo "1162-RULING-CONCERNS-OTHER-LETTER" "Es gibt eine tatsächliche Entscheidung, sie betrifft jedoch den anderen Brief X."
      (annulmentRules m letterLost { annulment with paper := "Fremder Brief X" }),
    demo "1162-CERTIFICATE-FOUND-AFTER-EFFECTIVE-RULING" "Nach dem wirksamen Ausspruch zur Kraftlosigkeit wurde der früher abhandengekommene Brief wieder aufgefunden. Der historische Wirksamkeitseintritt und ein heute denkbarer neuer Aufgebotsgrund werden getrennt beurteilt."
      (annulmentRules m { letterLost with lossGroundLegallyContinues := .no } annulment),
    demo "1163-SECURED-CLAIM-NEVER-AROSE" "Die Hypothek ist für eine bestimmte zukünftige Forderung bestellt. Bis zum Prüfzeitpunkt ist diese nachweislich nicht entstanden."
      [unarisenClaimOwnerRule ownerBeforeDelivery .yes],
    demo "1163-CLAIM-ORIGIN-OPEN" "Die formale Bestellung ist belegt. Ob die dazugehörige Forderung entstanden ist, ist weder belegt noch ausgeschlossen."
      [unarisenClaimOwnerRule ownerBeforeDelivery .unknown],
    demo "1163-CLAIM-ORIGIN-ESTABLISHED" "Die konkret gesicherte Forderung ist nachweislich schon vor dem Prüfzeitpunkt entstanden."
      [unarisenClaimOwnerRule ownerBeforeDelivery .no],
    demo "1163-EXTINCTION-OUTSIDE-DEBTOR-RECOURSE" "Die zuvor bestehende Forderung ist durch einen wirksamen Erlass vollständig erloschen. Ein Ersatzübergang nach § 1164 ist nach rechtlicher Prüfung ausgeschlossen."
      [ordinaryExtinctionOwnerRule byExpiry],
    demo "1163-EXPIRY-DOES-NOT-DECIDE-POSSIBLE-RECOURSE" "Der Forderungsausschnitt ist sicher erloschen. Ob derselbe Umfang nach § 1164 auf den persönlichen Schuldner übergeht, ist im konkreten Fall noch offen."
      [ordinaryExtinctionOwnerRule { byExpiry with noOtherwiseApplicableDebtorRecourse := .unknown }],
    demo "1163-EARLIER-EFFECT-BEFORE-FIRST-HANDOVER" "Die erste rechtlich wirksame Übergabe des Briefs erfolgte am 5. März. Die Prüfung wertet die Eigentümerzuordnung am 5. Februar aus."
      [beforeDeliveryOwnerRule beforeDelivery],
    demo "1163-EFFECTIVE-HANDOVER-IS-ALREADY-COMPLETE" "Bei der Bewertung am 6. März wurde die Übergabe des Briefes bereits wirksam am Tag zuvor vollzogen."
      [beforeDeliveryOwnerRule { beforeDelivery with ownerPosition := { ownerBeforeDelivery with assessment := happened 3 6 } }],
    demo "1163-VALID-DELIVERY-SUBSTITUTE-IS-EQUIVALENT" "Die rechtlich wirksame Vereinbarung über die Aushändigung des Briefs beim Grundbuchamt ersetzt die Übergabe. Sie wurde für den konkret geprüften Zeitpunkt bereits vollständig festgestellt."
      [beforeDeliveryOwnerRule { beforeDelivery with ownerPosition := { ownerBeforeDelivery with assessment := happened 3 5 } }],
    demo "1163-UNKNOWN-WHETHER-DELIVERY-OR-SUBSTITUTE" "Die konkrete Briefhypothek und der Eigentümer sind bestimmt. Zum rechtlich erheblichen Übergabeereignis fehlt ein ausreichend zugeordneter Beleg."
      [beforeDeliveryOwnerRule { beforeDelivery with delivery := .unknown }],
    demo "1163-BOOK-MORTGAGE-HAS-NO-PENDING-LETTER" "Die Erteilung des Hypothekenbriefs ist wirksam ausgeschlossen. Die besonderen Rechtsfolgen bis zur Übergabe eines Briefes werden separat beurteilt."
      [beforeDeliveryOwnerRule { beforeDelivery with letter := .book .yes }],
    demo "1164-DEBTOR-AND-OWNER-GET-DIFFERENT-PARTS" "Der persönliche Schuldner befriedigt 6.000 Cent. Gegen die Eigentümerin hat er auf die konkrete Befriedigung bezogenen Ersatz von 4.000 Cent. Der befriedigte Forderungsausschnitt ist erloschen."
      (satisfactionAllocationRules payment (.eligible regress)),
    demo "1164-RECOURSE-AGAINST-LEGAL-PREDECESSOR" "Der gesondert bezeichnete Ersatzanspruch besteht gegen einen anderen als den derzeitigen Eigentümer. Die Person ist als Rechtsvorgänger der Eigentümerin hinsichtlich dieses Grundstücks rechtlich festgestellt."
      (satisfactionAllocationRules payment (.eligible againstPredecessor)),
    demo "1164-FULL-RECOURSE-WITHIN-PARTIAL-SATISFACTION" "Der Ersatzanspruch erreicht den gesamten konkret befriedigten Ausschnitt. Die restliche Gläubigerforderung steht außerhalb des hier aufgeteilten Zahlungsbetrags."
      (satisfactionAllocationRules payment (.eligible { regress with amount := money 10000 })),
    demo "1164-NO-RECOURSE-OWNER-CAN-GET-EXTINGUISHED-PART" "Der persönliche Schuldner hat rechtswirksam bezahlt. Ersatzansprüche gegen die Eigentümerin und ihre Rechtsvorgänger sind im geprüften Umfang nachweislich ausgeschlossen."
      (satisfactionAllocationRules payment (.none .yes)),
    demo "1164-OPEN-RECOURSE-DOES-NOT-ALLOCATE-ALL-TO-OWNER" "Befriedigung und Erlöschen sind belegt. Ob und in welcher Höhe Ersatzansprüche bestehen, ist noch ungeklärt."
      (satisfactionAllocationRules payment .unknown),
    demo "1164-MERGER-OF-CLAIM-AND-DEBT" "Beim persönlichen Schuldner vereinigen sich genau die gesicherte Forderung und die dazugehörige Schuld. Umfang und Ersatzanspruch werden gesondert festgestellt."
      (satisfactionAllocationRules merger (.eligible regress)),
    demo "1164-MERGER-BY-SUCCESSION-IN-THE-FORMER-CREDITOR" "Die persönliche Schuld geht im rechtlich bestimmten Vereinigungsvorgang auf den bisherigen Gläubiger über. Der konkret festgestellte Ersatzanspruch steht derselben Person in der neu vereinten Stellung zu."
      (satisfactionAllocationRules mergerInFormerCreditor (.eligible { regress with entitledDebtor := ownerAndDebtor.creditor })),
    demo "1164-MERGER-PERSON-IS-WRONG" "Die Akte bezeichnet einen Dritten als die Person der Vereinigung, obwohl der konkret geprüfte persönliche Schuldner als Beteiligter geführt wird."
      (satisfactionAllocationRules { merger with method := .merger "Dritte Dora" .yes } (.eligible regress)),
    demo "1165-WAIVER-DESTROYS-RECOVERABLE-COLLATERAL" "Gabriel verzichtet rechtlich wirksam auf die Hypothek. Der persönliche Schuldner hätte aus der Hypothek ursprünglich 3.300 Cent Ersatz erlangen können. Wegen des Verzichts verbleibt kein realisierbarer Betrag."
      (dispositionReleaseRules ownerAndDebtor waiver lossOfRight),
    demo "1165-CANCELLATION-1183" "Gabriel hebt die Hypothek nach § 1183 rechtswirksam auf. Der ohne Aufhebung erzielbare, durch die Aufhebung verlorene Ersatz ist beziffert."
      (dispositionReleaseRules ownerAndDebtor { waiver with kind := .cancellation1183 } lossOfRight),
    demo "1165-PRIORITY-GRANT-PARTIAL-IMPAIRMENT" "Ein anderes Recht erhält Vorrang. Von 3.300 Cent hypothetisch aus der Hypothek realisierbarem Ersatz würden ohne die Rangänderung alle, nach der Rangänderung nur noch 1.200 Cent erzielt."
      (dispositionReleaseRules ownerAndDebtor { waiver with kind := .grantPriority "Niederrangiges Recht N" } rankDamage),
    demo "1165-PRIORITY-GRANT-WITHOUT-LOSS" "Das andere Recht erhält Vorrang. Der tatsächlich im Modell kontrafaktisch ermittelte realisierbare Ersatz ist vor und nach dieser Verfügung gleich hoch."
      (dispositionReleaseRules ownerAndDebtor { waiver with kind := .grantPriority "Niederrangiges Recht N" }
        { rankDamage with recoverableDespiteDisposition := rankDamage.recoverableWithoutDisposition }),
    demo "1165-UNPROVEN-COUNTERFACTUAL-RECOVERY" "Der wirksame Verzicht ist belegt. Die Höhe des realisierbaren Ersatzes in beiden rechtlich relevanten Verläufen steht noch nicht fest."
      (dispositionReleaseRules ownerAndDebtor waiver { lossOfRight with bothAmountsLegallyEstablished := .unknown }),
    demo "1165-INOPERATIVE-DISPOSITION" "Die Verfügung ist als Verzicht bezeichnet. Ihre rechtliche Wirksamkeit hinsichtlich dieser Hypothek ist ausdrücklich verneint."
      (dispositionReleaseRules ownerAndDebtor { waiver with legallyEffectiveInThisScope := .no } lossOfRight),
    demo "1166-OWNER-RECOURSE-PROMPT-NOTICE-OMITTED" "Der Gläubiger betreibt die Zwangsversteigerung. Dieter hätte bei Befriedigung gegen die Eigentümerin einen Ersatzanspruch. Er wird trotz tunlicher Möglichkeit nicht unverzüglich benachrichtigt. Der kausal nachgewiesene Schaden beträgt 2.500 Cent bei einem Ausfall von 3.700 Cent."
      (auctionNotificationRules auction noNotice actualAuctionDamage),
    demo "1166-DAMAGE-IS-CAPPED-BY-ACTUAL-SHORTFALL" "Der kausal nachgewiesene Schaden übersteigt den geltend gemachten Ausfall aus der Zwangsversteigerung. Geprüft wird das Verweigerungsrecht hinsichtlich des konkret geltend gemachten Ausfalls."
      (auctionNotificationRules auction noNotice { actualAuctionDamage with damageDueToOmission := money 4200 }),
    demo "1166-ONLY-PREDECESSOR-OWES-RECOURSE" "Ein Ersatzanspruch kommt im bezeichneten Umfang nur gegen den Rechtsvorgänger der Eigentümerin in Betracht. Der in § 1166 geprüfte eigene Ersatzanspruch gegen die Eigentümerin ist damit nicht belegt."
      (auctionNotificationRules { auction with recoveryFromOwnerIfSatisfied := .eligible againstPredecessor } noNotice actualAuctionDamage),
    demo "1166-ACTUALLY-PROMPT-NOTICE" "Der Gläubiger benachrichtigt Dieter über genau dieses Verfahren in nachweislich unverzüglicher und rechtlich einschlägiger Weise."
      (auctionNotificationRules auction { noNotice with records := [properNotification] } actualAuctionDamage),
    demo "1166-ONLY-LATE-NOTICE" "Der Gläubiger hat eine Mitteilung irgendwann nach Beginn des Verfahrens gesendet. Die konkrete Mitteilung war rechtlich nicht unverzüglich und weitere Benachrichtigungen sind ausgeschlossen."
      (auctionNotificationRules auction
        { noNotice with records := [{ properNotification with reachedDebtor := happened 6 18, timelyUnder1166 := .no }] } actualAuctionDamage),
    demo "1166-OTHER-PROCEEDING-NOT-FORCED-AUCTION" "Der Gläubiger betreibt allein eine andere Vollstreckungsmaßnahme, deren Gleichstellung mit der Zwangsversteigerung nicht in Frage steht."
      (auctionNotificationRules { auction with process := .otherExecution } noNotice actualAuctionDamage),
    demo "1166-IMPRACTICABILITY-EXCUSES-OMISSION" "Die unverzügliche Benachrichtigung war nach ausdrücklicher rechtlicher Beurteilung im Verfahren untunlich. Der Auktionsausfall ist noch nicht festgestellt."
      (auctionNotificationRules { auction with noticeImpracticable := .yes } noNotice { actualAuctionDamage with outcome := .unknown }),
    demo "1166-IMPRACTICABILITY-IS-OPEN" "Der Gläubiger hat nicht unverzüglich benachrichtigt. Die Gründe und rechtliche Erheblichkeit einer möglichen Untunlichkeit bleiben jedoch ungeklärt."
      (auctionNotificationRules { auction with noticeImpracticable := .unknown } noNotice actualAuctionDamage),
    demo "1166-DAMAGE-CAUSATION-NOT-ATTRIBUTABLE" "Ersatzanspruch, erwartete Benachrichtigung und Ausfall sind belegt. Der angegebene Schaden beruht nach der rechtlichen Vorprüfung auf einem anderen Grund."
      (auctionNotificationRules auction noNotice { actualAuctionDamage with amountOfDamageAttributedToOmission := .no }),
    demo "1166-INCOMPLETE-NOTIFICATION-REVIEW" "Die vorgelegte Akte enthält keine Benachrichtigung. Sie ist nachweislich nicht vollständig hinsichtlich aller Benachrichtigungen im fraglichen Zeitraum."
      (auctionNotificationRules auction { noNotice with allRelevantNotificationsReviewed := .no } actualAuctionDamage)
  ]

end GermanLegalLean.BGB.MortgageOwnerAndDebtorProtection
