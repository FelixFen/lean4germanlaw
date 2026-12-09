import GermanLegalLean.Statutes.BGB.MortgageOwnerSatisfaction

namespace GermanLegalLean.BGB.MortgageTransferAndLetterReliance

open AvoidanceGrounds (Moment Observation)
open MortgageEstablishmentAndScope (ActiveSecurity MortgageRef Money)
open MortgageDefensesAndRegister (MortgageRegime CorrectionUse)
open MortgageOwnerSatisfaction (OwnerCase MortgageNotice)
open PerformanceBreach (Occurrence Record)

abbrev splitRankSource := "bgb.1151.1.no-owners-consent-for-ranking-parts"
abbrev partialIssueSource := "bgb.1152.1.optional-partial-certificate"
abbrev partialConsentSource := "bgb.1152.1.no-owners-consent-for-issuing-partial-certificate"
abbrev substitutionSource := "bgb.1152.2.replacement-limited-to-the-part"
abbrev transitionSource := "bgb.1153.1.1.transfer-of-claim-also-transfers-mortgage"
abbrev claimOnlySource := "bgb.1153.2.1.claim-cannot-be-transferred-in-isolation"
abbrev mortgageOnlySource := "bgb.1153.2.1.mortgage-cannot-be-transferred-in-isolation"
abbrev writingSource := "bgb.1154.1.1.written-assignment-and-certificate-delivery"
abbrev deliverySource := "bgb.1154.1.1.1117-applies-to-certificate-delivery"
abbrev certificationSource := "bgb.1154.1.2.prior-holder-certifies-at-own-cost-upon-request"
abbrev entryInsteadSource := "bgb.1154.2.1.entry-may-replace-writing"
abbrev bookTransferSource := "bgb.1154.3.1.book-mortgage-transfer-under-873-and-878"
abbrev chainSource := "bgb.1155.1.connected-certified-chain-has-register-effect"
abbrev courtLinkSource := "bgb.1155.2.court-order-equivalent"
abbrev statutoryLinkSource := "bgb.1155.2.authenticated-acknowledgment-of-statutory-transfer"
abbrev noGeneralProtectionSource := "bgb.1156.1.sections-406-to-408-do-not-apply-to-mortgage-relation"
abbrev terminationKeepsEffectSource := "bgb.1156.2.owner-notice-to-former-creditor-remains-effective"
abbrev terminationExceptionsSource := "bgb.1156.2.knowledge-or-registration-blocks-protected-notice"

private def premise (label : String) (value : Evidence) (refs : List String) : Guard :=
  .fact label value refs
private def gap (label : String) (refs : List String) : Guard := premise label .unknown refs
private def asTick (o : Observation) : Option Tick := o.when?.bind Moment.tick?
private def sameMoment (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a
private def branch (id : String) (refs : List String) (subject outcome : String) (guard : Guard)
    (event : Observation := .unknown) : Branch String := ⟨id, refs, subject, outcome, guard, asTick event⟩

private def order (earlier later : Observation) (refs : List String) (strict : Bool := false) : Guard :=
  let label := if strict then "Zugeteilter erster Vorgang liegt vor dem zweiten" else "Zugeteilter erster Vorgang liegt spätestens beim zweiten vor"
  match earlier, later with
  | .occurred a, .occurred b =>
    if strict && sameMoment a b then gap (label ++ ". Reihenfolge an gleicher Zeitmarke ist offen") refs
    else .check label (a.noLaterThan b)
  | .disputed, _ | _, .disputed => premise label .disputed refs
  | .absent, _ | _, .absent => premise label .no refs
  | _, _ => gap label refs

private def latest (first second : Observation) : Observation :=
  match first, second with
  | .occurred a, .occurred b => .occurred (if a.noLaterThan b then b else a)
  | .disputed, _ | _, .disputed => .disputed
  | _, _ => .unknown

inductive LetterForm where
  | letter (id : String) (issued : Observation) (issuedForMortgage : Evidence)
  | book (letterLegallyExcluded : Evidence)
  | unknown | disputed
  deriving Repr

structure ClaimPart where
  claim : String
  mortgage : String
  amount : Money
  legallyFromThisDivision : Evidence := .unknown
  deriving Repr

structure Division where
  id : String
  original : ActiveSecurity
  dividedAt : Observation := .unknown
  divisionLegallyEffective : Evidence := .unknown
  originalAmount : Money
  parts : List ClaimPart
  complete : Evidence := .unknown
  letter : LetterForm := .unknown
  deriving Repr

def Division.guard (d : Division) : Guard :=
  let m := d.original.mortgage
  let refs := [splitRankSource, partialIssueSource]
  .all [d.original.guard,
    .check "Teilungsakte und bezeichnete Teilforderungen und Teilhypotheken sind eindeutig"
      (!d.id.isEmpty &&
       (d.parts.map (·.claim)).eraseDups.length == d.parts.length &&
       (d.parts.map (·.mortgage)).eraseDups.length == d.parts.length &&
       d.parts.all (fun p => !p.claim.isEmpty && !p.mortgage.isEmpty && p.claim != m.securedClaim &&
         p.mortgage != m.id && p.amount.positive && p.amount.currencyUnit == d.originalAmount.currencyUnit)),
    .check "Bezeichnete Teilbeträge überschreiten den vor der Teilung rechtlich bestimmten Gesamtumfang nicht"
      (d.originalAmount.positive && (d.parts.map (·.amount.units)).sum ≤ d.originalAmount.units),
    premise "Bei abschließend erfassten Teilen ergeben mindestens zwei Teile zusammen den Gesamtbetrag"
      (if d.complete == .yes && (d.parts.length < 2 || (d.parts.map (·.amount.units)).sum != d.originalAmount.units)
       then .disputed else .yes) refs,
    d.dividedAt.seen m.asOf "Rechtlich wirksame Teilung der genau bezeichneten gesicherten Forderung" refs,
    order d.original.began d.dividedAt refs,
    premise "Die Teilung der ursprünglichen Forderung ist rechtlich wirksam" d.divisionLegallyEffective refs]

private def Division.hasPart (d : Division) (partHypothek partClaim : String) (refs : List String) : Guard :=
  match d.parts.find? (fun p => p.mortgage == partHypothek && p.claim == partClaim) with
  | some p => premise "Die bezeichnete Teilhypothek gehört zum zugeordneten Teil derselben Forderungsteilung"
      p.legallyFromThisDivision refs
  | none => if d.complete == .yes || d.parts.any (fun p => p.mortgage == partHypothek || p.claim == partClaim) then .bottom
    else premise "Zuordnung des konkreten Teilanspruchs ist in der Teilungsakte noch offen"
      (if d.complete == .disputed then .disputed else .unknown) refs

structure InternalRankChange where
  id : String
  division : String
  land : String
  yieldingMortgage : String
  yieldingClaim : String
  advancingMortgage : String
  advancingClaim : String
  relationChanged : Observation := .unknown
  requirementsApartFromOwnersConsent : Evidence := .unknown
  concernsOnlyTheirInterrelation : Evidence := .unknown
  deriving Repr

def rankRules (d : Division) (r : InternalRankChange) : List (Branch String) :=
  let refs := [splitRankSource]
  let scope := Guard.all [d.guard,
    .check "Rangänderung betrifft unterschiedliche Teilhypotheken derselben Forderung und desselben Grundstücks"
      (!r.id.isEmpty && d.id == r.division && r.land == d.original.mortgage.land.id &&
        r.yieldingMortgage != r.advancingMortgage && r.yieldingClaim != r.advancingClaim),
    d.hasPart r.yieldingMortgage r.yieldingClaim refs, d.hasPart r.advancingMortgage r.advancingClaim refs,
    premise "Rangänderung betrifft gerade das Rangverhältnis dieser Teile untereinander"
      r.concernsOnlyTheirInterrelation refs]
  [branch "1151-owner-consent-unnecessary-for-relative-ranking-of-parts" refs r.id
      "Für die Rangänderung zwischen den zugeordneten Teilhypotheken ist die Zustimmung des Eigentümers entbehrlich."
      scope d.dividedAt,
   branch "1151-confirmed-internal-rank-change" refs r.id
      "Die Voraussetzungen des belegten Rangwechsels zwischen diesen Teilhypotheken sind im geprüften Ausschnitt erfüllt."
      (.all [scope, r.relationChanged.seen d.original.mortgage.asOf "Wirksame Rangänderung ist im Grundbuchverfahren vollzogen" refs,
        order d.dividedAt r.relationChanged refs,
        premise "Die weiteren Voraussetzungen des konkreten Rangwechsels sind belegt" r.requirementsApartFromOwnersConsent refs])
      r.relationChanged]

structure PartialCertificate where
  request : String
  division : String
  land : String
  claimPart : String
  mortgagePart : String
  previousLetter : String
  newLetter : String
  produced : Observation := .unknown
  competentProductionForThisPart : Evidence := .unknown
  originalLetterStillRelevant : Evidence := .unknown
  deriving Repr

def partialLetterRules (d : Division) (p : PartialCertificate) : List (Branch String) :=
  let m := d.original.mortgage
  let refs := [partialIssueSource, substitutionSource]
  let paper := match d.letter with
    | .letter .. => .top
    | .book excluded => premise "Bei der bezeichneten Hypothek ist die Erteilung eines Hypothekenbriefs erlaubt"
        (match excluded with | .yes => .no | .no | .unknown => .unknown | .disputed => .disputed) refs
    | .unknown => gap "Brieferteilung und bestehender Hypothekenbrief müssen beurteilt werden" refs
    | .disputed => premise "Brieferteilung für diese Hypothek ist streitig" .disputed refs
  let base := Guard.all [d.guard, .check "Teilbrief betrifft die zugeordnete Teilung und das konkrete Grundstück"
      (!p.request.isEmpty && p.division == d.id && p.land == m.land.id),
    d.hasPart p.mortgagePart p.claimPart refs, paper]
  let priorIssuance := match d.letter with
    | .letter id issued correct => .all [
        .check "Der bisherige Brief ist konkret bezeichnet und derselben Hypothek zugeordnet"
          (!id.isEmpty && id == p.previousLetter),
        premise "Für diese Hypothek gilt erfolgte und rechtlich einschlägige Brieferteilung" correct refs,
        order issued p.produced refs]
    | _ => gap "Bezeichneter bisheriger Brief im Herstellungszeitpunkt" refs
  let replacement := Guard.all [base, .check "Der neue Teilbrief ist vom bisherigen Brief unterscheidbar"
      (!p.newLetter.isEmpty && p.newLetter != p.previousLetter),
    p.produced.seen m.asOf "Teilhypothekenbrief ist hergestellt" refs,
    order d.dividedAt p.produced refs, priorIssuance,
    premise "Herstellung ist für genau diese Teilhypothek wirksam erfolgt" p.competentProductionForThisPart refs,
    premise "Der ersetzte Brief war für genau diesen Teil noch das maßgebliche Papier" p.originalLetterStillRelevant refs]
  [branch "1152-may-produce-certificate-for-this-part" [partialIssueSource] p.mortgagePart
      "Für den bezeichneten Teil darf ein Teilhypothekenbrief hergestellt werden." base d.dividedAt,
   branch "1152-owners-consent-not-required-for-partial-certificate" [partialConsentSource] p.mortgagePart
      "Die Herstellung dieses Teilhypothekenbriefs setzt keine Zustimmung des Grundstückseigentümers voraus." base d.dividedAt,
   branch "1152-produced-partial-certificate-replaces-old-only-for-this-part" [substitutionSource] p.mortgagePart
      s!"Der hergestellte Teilhypothekenbrief {p.newLetter} ersetzt den bisherigen Brief {p.previousLetter} für den bezeichneten Forderungsteil."
      replacement p.produced]

inductive ReceivableKind where
  | principal
  | ongoingAccessory (privilegedUnder1158 : Evidence)
  | arrears | pursuitCostsUnder1118 | unknown | disputed
  deriving Repr

private def ReceivableKind.transferRegime : ReceivableKind → Evidence
  | .principal | .ongoingAccessory _ => .yes
  | .arrears | .pursuitCostsUnder1118 => .no
  | .unknown => .unknown | .disputed => .disputed

private def ReceivableKind.ownerProtectionExclusion : ReceivableKind → Evidence
  | .principal => .yes
  | .ongoingAccessory .yes | .arrears | .pursuitCostsUnder1118 => .no
  | .ongoingAccessory .no => .yes
  | .ongoingAccessory .unknown | .unknown => .unknown
  | .ongoingAccessory .disputed | .disputed => .disputed

inductive TransferIntent where
  | ordinaryClaimTransfer
  | claimWithExpressExclusionOfMortgage
  | mortgageWithExpressExclusionOfClaim
  | unknown | disputed
  deriving Repr

structure AssignmentBase where
  id : String
  security : ActiveSecurity
  registry : String
  newCreditor : String
  kind : ReceivableKind := .unknown
  letter : LetterForm := .unknown
  agreement : Observation := .unknown
  intent : TransferIntent := .unknown
  bilateralAgreementConfirmed : Evidence := .unknown
  transferableAndOtherwiseEffective : Evidence := .unknown
  deriving Repr

def AssignmentBase.scope (a : AssignmentBase) : Guard :=
  let m := a.security.mortgage
  let refs := [transitionSource, writingSource, bookTransferSource]
  .all [a.security.guard,
    .check "Gläubigerwechsel, zuständiges Grundbuchamt und verschiedener neuer Gläubiger sind bezeichnet"
      (!a.id.isEmpty && !a.registry.isEmpty && !a.newCreditor.isEmpty && a.newCreditor != m.creditor),
    premise "Diese Forderungsposition unterliegt den besonderen Hypothekenübertragungsregeln"
      a.kind.transferRegime refs]

def AssignmentBase.coherentIntent (a : AssignmentBase) : Guard :=
  premise "Die Abtretung enthält keinen ausdrücklichen Ausschluss der zugehörigen Hypothek oder Forderung"
    (match a.intent with
      | .ordinaryClaimTransfer => .yes
      | .claimWithExpressExclusionOfMortgage | .mortgageWithExpressExclusionOfClaim => .no
      | .unknown => .unknown | .disputed => .disputed) [transitionSource, claimOnlySource, mortgageOnlySource]

def independentTransferRules (a : AssignmentBase) : List (Branch String) :=
  let m := a.security.mortgage
  let intent (mortgage : Bool) : Guard := premise "Übertragung soll den jeweils anderen Akzessorietätsgegenstand ausdrücklich ausschließen"
    (match a.intent with
      | .claimWithExpressExclusionOfMortgage => if mortgage then .no else .yes
      | .mortgageWithExpressExclusionOfClaim => if mortgage then .yes else .no
      | .ordinaryClaimTransfer => .no
      | .unknown => .unknown | .disputed => .disputed) [claimOnlySource, mortgageOnlySource]
  let scope := Guard.all [a.scope, a.agreement.seen m.asOf "Vereinbarung mit dem konkret behaupteten isolierten Übertragungsinhalt" [claimOnlySource, mortgageOnlySource],
    premise "Inhaltliche Einigung der Parteien über gerade den bezeichneten Vorgang ist belegt"
      a.bilateralAgreementConfirmed [claimOnlySource, mortgageOnlySource]]
  [branch "1153-express-claim-transfer-without-mortgage-barred" [claimOnlySource] m.securedClaim
      "Die Forderung kann im betrachteten Sicherungsverhältnis nicht isoliert übertragen werden."
      (.all [scope, intent false]) a.agreement,
   branch "1153-express-mortgage-transfer-without-claim-barred" [mortgageOnlySource] m.id
      "Die Hypothek kann im betrachteten Sicherungsverhältnis nicht isoliert übertragen werden."
      (.all [scope, intent true]) a.agreement]

structure EstablishedClaimTransfer where
  claim : String
  mortgage : String
  former : String
  successor : String
  legalGround : String
  effectiveAt : Observation := .unknown
  claimAlreadyPassedUnderIndependentLaw : Evidence := .unknown
  otherStatutoryConsequencesDoNotDisplace1153 : Evidence := .unknown
  deriving Repr

def accessoryTransitionRule (s : ActiveSecurity) (kind : ReceivableKind) (r : EstablishedClaimTransfer) : Branch String :=
  let m := s.mortgage
  let refs := [transitionSource]
  branch "1153-mortgage-follows-independently-established-claim-transfer" refs m.id
    s!"Die bezeichnete Hypothek folgt dem belegten Übergang der Forderung auf {r.successor}."
    (.all [s.guard,
      .check "Beweis betrifft dieselbe Forderung und Hypothek und einen identifizierten anderen Gläubiger"
        (r.claim == m.securedClaim && r.mortgage == m.id && r.former == m.creditor &&
          !r.successor.isEmpty && r.successor != r.former && !r.legalGround.isEmpty),
      r.effectiveAt.seen m.asOf "Der nach eigenständigem Tatbestand belegte Forderungsübergang ist eingetreten" refs,
      order s.began r.effectiveAt refs,
      premise "Die Forderungsposition unterliegt der Regel des § 1153" kind.transferRegime refs,
      premise "Die Forderung ist aus dem bezeichneten eigenständigen Rechtsgrund tatsächlich übergegangen"
        r.claimAlreadyPassedUnderIndependentLaw refs,
      premise "Eine eigenständige gesetzliche Folge für diese Hypothekenposition ist für den konkreten Fall geprüft"
        r.otherStatutoryConsequencesDoNotDisplace1153 refs]) r.effectiveAt

structure AssignmentWriting where
  id : String
  matter : String
  claim : String
  signer : String
  atTime : Observation := .unknown
  issuedInStatutoryWriting : Evidence := .unknown
  belongsToThisAgreement : Evidence := .unknown
  deriving Repr

structure AssignmentEntry where
  id : String
  matter : String
  claim : String
  mortgage : String
  land : String
  registry : String
  assignee : String
  atTime : Observation := .unknown
  enteredThisAssignmentValidly : Evidence := .unknown
  deriving Repr

private def AssignmentWriting.guard (w : AssignmentWriting) (a : AssignmentBase) : Guard :=
  let m := a.security.mortgage
  let refs := [writingSource]
  .all [.check "Urkunde betrifft die konkrete Abtretung und den bezeichneten bisherigen Gläubiger"
      (!w.id.isEmpty && w.matter == a.id && w.claim == m.securedClaim && w.signer == m.creditor),
    w.atTime.seen m.asOf "Abtretungserklärung in Schriftform ist erteilt worden" refs,
    premise "Die gesetzliche Schriftform ist eingehalten" w.issuedInStatutoryWriting refs,
    premise "Erklärung betrifft genau die für diesen Vorgang maßgebliche Abtretung" w.belongsToThisAgreement refs]

private def AssignmentEntry.guard (e : AssignmentEntry) (a : AssignmentBase) (refs : List String) : Guard :=
  let m := a.security.mortgage
  .all [.check "Grundbuchvorgang erfasst die konkret bezeichnete Abtretung für den richtigen neuen Gläubiger"
      (!e.id.isEmpty && e.matter == a.id && e.claim == m.securedClaim && e.mortgage == m.id &&
        e.land == m.land.id && e.registry == a.registry && e.assignee == a.newCreditor),
    e.atTime.seen m.asOf "Eintragung der Abtretung ist erfolgt" refs,
    premise "Einschlägige Abtretung ist im Grundbuch wirksam eingetragen" e.enteredThisAssignmentValidly refs]

inductive AssignmentDelivery where
  | physical (transferredThisLetter : Evidence)
  | alreadyPossessed (assigneePossessedAtAgreement : Evidence)
  | indirectPossession (assignorPossessed : Evidence) (effectiveArrangement : Evidence)
  | assignedRightToReturn (thirdPossessor : String) (thirdPossesses : Evidence) (rightToReturnAssigned : Evidence)
  | agreedAccessAtRegister (registry : String) (effectiveDeliveryEntitlement : Evidence)
  | unknown | disputed
  deriving Repr

structure DeliveryRecord where
  matter : String
  mortgage : String
  land : String
  paper : String
  giver : String
  receiver : String
  event : Observation := .unknown
  assignorControlsDelivery : Evidence := .unknown
  method : AssignmentDelivery := .unknown
  deriving Repr

structure DeliveryPresumption where
  mortgage : String
  paper : String
  possessor : String
  possession : Observation := .unknown
  genuinePossession : Evidence := .unknown
  rebuttedWithProof : Evidence := .unknown
  deriving Repr

structure LetterAssignment where
  base : AssignmentBase
  writing : Option AssignmentWriting := none
  entered : Option AssignmentEntry := none
  delivery : Option DeliveryRecord := none
  presumption : Option DeliveryPresumption := none
  deriving Repr

private def AssignmentBase.letterMode (a : AssignmentBase) : Guard :=
  let refs := [writingSource, deliverySource]
  match a.letter with
  | .letter paper _ _ => .check "Briefhypothek ist konkret bestimmt" !paper.isEmpty
  | .book excluded => premise "Erteilung des Hypothekenbriefs ist bei dieser Hypothek rechtlich möglich"
      (match excluded with | .yes => .no | .no => .unknown | .disputed => .disputed | .unknown => .unknown) refs
  | .unknown => gap "Brief- oder Buchhypothek am vorgesehenen Wechselzeitpunkt" refs
  | .disputed => premise "Brief- oder Buchhypothek am vorgesehenen Wechselzeitpunkt ist streitig" .disputed refs

private def AssignmentBase.issuedBy (a : AssignmentBase) (paper : String) (time : Observation)
    (refs : List String) : Guard :=
  match a.letter with
  | .letter id issued correct => .all [
      .check "Der maßgebliche Hypothekenbrief ist konkret identifiziert und unvertauscht" (!paper.isEmpty && id == paper),
      premise "Authentischer Brief wurde gerade für diese Hypothek erteilt" correct refs,
      order issued time refs]
  | .book excluded => premise "Es gibt einen Hypothekenbrief als Träger der Übertragung"
      (match excluded with | .yes => .no | .no => .unknown | .unknown => .unknown | .disputed => .disputed) refs
  | .unknown => gap "Authentischer Brief und Ausstellungszeitpunkt sind der Hypothek zuzuordnen" refs
  | .disputed => premise "Erteilung und Zuordnung des Briefs sind streitig" .disputed refs

private def DeliveryRecord.binds (d : DeliveryRecord) (a : AssignmentBase) : Guard :=
  let m := a.security.mortgage
  let refs := [deliverySource]
  let method := match d.method with
    | .physical given => premise "Dieser Brief wurde vom bisherigen Gläubiger zur Übergabe tatsächlich verschafft" given refs
    | .alreadyPossessed held => .all [order a.agreement d.event refs, order d.event a.agreement refs,
        premise "Neuer Gläubiger besaß den Brief bereits bei der wirksamen Einigung" held refs]
    | .indirectPossession held arrangement => .all [
        premise "Der bisherige Gläubiger besaß den konkreten Brief" held refs,
        premise "Das wirksame Besitzmittlungsverhältnis gibt dem neuen Gläubiger mittelbaren Briefbesitz" arrangement refs]
    | .assignedRightToReturn third actual assigned => .all [
        .check "Ein von den Abtretungsparteien verschiedener dritter Briefbesitzer ist bestimmt"
          (!third.isEmpty && third != m.creditor && third != a.newCreditor),
        premise "Gerade dieser Dritte besaß den geprüften Hypothekenbrief" actual refs,
        premise "Der bisherige Gläubiger hat den betreffenden Herausgabeanspruch wirksam abgetreten" assigned refs]
    | .agreedAccessAtRegister office agree => .all [
        .check "Aushändigungsbefugnis betrifft das zuständige Grundbuchamt" (office == a.registry),
        premise "Eine wirksame Abrede gibt dem neuen Gläubiger das Recht, gerade diesen Brief beim Grundbuchamt abzuholen"
          agree refs]
    | .unknown => gap "Briefübergabe und mögliche Ersatzform nach § 1117" refs
    | .disputed => premise "Einschlägige Briefübergabeform ist streitig" .disputed refs
  let prior := match d.method with
    | .agreedAccessAtRegister .. => match a.letter with
      | .letter id _ _ => .check "Vereinbarung bezieht sich auf den eindeutig bezeichneten Brief" (!id.isEmpty && id == d.paper)
      | _ => a.letterMode
    | _ => a.issuedBy d.paper d.event refs
  .all [.check "Briefübergabe ist der identischen Abtretung, Hypothek und den richtigen Gläubigern zugeordnet"
      (d.matter == a.id && d.mortgage == m.id && d.land == m.land.id && d.giver == m.creditor && d.receiver == a.newCreditor),
    d.event.seen m.asOf "Bezeichneter Übergabevorgang oder vereinbarter Übergabeersatz ist erfolgt" refs,
    order a.security.began d.event refs,
    premise "Der bisherige Gläubiger bewirkte die Übergabe oder den Ersatz in wirksamer Weise" d.assignorControlsDelivery refs,
    prior, method]

def DeliveryPresumption.guard (d : DeliveryPresumption) (a : AssignmentBase) : Guard :=
  let m := a.security.mortgage
  let refs := [deliverySource, MortgageEstablishmentAndScope.possessionPresumptionSource]
  .all [.check "Besitzvermutung betrifft das richtige Papier und den neuen Gläubiger"
      (d.possessor == a.newCreditor && d.mortgage == m.id),
    d.possession.seen m.asOf "Briefbesitz des neuen Gläubigers liegt im geprüften Zeitraum vor" refs,
    match a.letter with
    | .letter id issued _ =>
      match issued, d.possession with
      | .occurred first, .occurred atPossession =>
        if id == d.paper && !first.noLaterThan atPossession then
          premise "Besitz des bereits erteilten Briefes vor dessen Erteilung ist widersprüchlich" .disputed refs
        else a.issuedBy d.paper d.possession refs
      | _, _ => a.issuedBy d.paper d.possession refs
    | _ => a.issuedBy d.paper d.possession refs,
    order a.security.began d.possession refs,
    premise "Inhaber besitzt das forderungsbezogene Original tatsächlich" d.genuinePossession refs,
    .deny (premise "Die Vermutung der Übergabe ist im konkreten Fall widerlegt" d.rebuttedWithProof refs)]

private def LetterAssignment.written (f : LetterAssignment) : Guard :=
  match f.writing with
  | some w => w.guard f.base
  | none => gap "Schriftliche Abtretungserklärung des bisherigen Gläubigers" [writingSource]

private def LetterAssignment.entry (f : LetterAssignment) : Guard :=
  match f.entered with
  | some e => e.guard f.base [entryInsteadSource]
  | none => gap "Einschlägiger Grundbucheintrag als Ersatz der Schriftform" [entryInsteadSource]

private def LetterAssignment.deliveryGuard (f : LetterAssignment) : Guard :=
  match f.delivery with
  | some d => d.binds f.base
  | none => gap "Tatsächlich vollzogene Briefübergabe oder gesetzlicher Übergabeersatz" [deliverySource]

private def LetterAssignment.presumed (f : LetterAssignment) : Guard :=
  match f.presumption with
  | some d => d.guard f.base
  | none => gap "Tatsächlicher Briefbesitz und Widerlegbarkeit der Übergabevermutung" [deliverySource]

private def AssignmentBase.underlyingAgreement (a : AssignmentBase) : Guard :=
  let m := a.security.mortgage
  let refs := [transitionSource, writingSource, bookTransferSource]
  .all [a.scope, a.coherentIntent,
    a.agreement.seen m.asOf "Bezeichneter Abtretungsvertrag zwischen bisherigem und neuem Gläubiger" refs,
    order a.security.began a.agreement refs,
    premise "Abtretungsbezogene Einigung der Parteien ist belegt" a.bilateralAgreementConfirmed refs,
    premise "Abtretbarkeit und Einigung erfüllen die weiteren Voraussetzungen einschließlich zeitlicher Fortwirkung"
      a.transferableAndOtherwiseEffective refs]

def LetterAssignment.verifiedTransfer (f : LetterAssignment) : Guard :=
  .all [f.base.underlyingAgreement, f.base.letterMode, .any [f.written, f.entry], f.deliveryGuard]

def LetterAssignment.transferUnderPresumption (f : LetterAssignment) : Guard :=
  .all [f.base.underlyingAgreement, f.base.letterMode, .any [f.written, f.entry], f.presumed]

def letterTransferRules (f : LetterAssignment) : List (Branch String) :=
  let a := f.base
  let m := a.security.mortgage
  let letter := Guard.all [a.scope, a.letterMode]
  let ordinary := Guard.all [a.underlyingAgreement, a.letterMode]
  let delivery := f.delivery.map (·.event) |>.getD .unknown
  let written := f.writing.map (·.atTime) |>.getD .unknown
  let entry := f.entered.map (·.atTime) |>.getD .unknown
  [branch "1154-delivery-or-statutory-substitute-is-evidenced" [deliverySource] m.id
      "Die Briefübergabe oder der im Fall zugeordnete gesetzliche Übergabeersatz ist belegt."
      (.all [letter, f.deliveryGuard]) delivery,
   branch "1154-possession-supports-rebuttable-presumption-of-delivery"
      [deliverySource, MortgageEstablishmentAndScope.possessionPresumptionSource] m.id
      "Der Briefbesitz des neuen Gläubigers trägt die widerlegliche Vermutung der Briefübergabe."
      (.all [letter, f.presumed]) (f.presumption.map (·.possession) |>.getD .unknown),
   branch "1154-letter-assignment-by-written-form-and-delivery" [writingSource, deliverySource, transitionSource] m.securedClaim
      "Abtretung und Übergang der zugehörigen Briefhypothek sind spätestens mit den belegten Voraussetzungen des Schriftformwegs eingetreten."
      (.all [ordinary, f.written, f.deliveryGuard]) (latest (latest a.agreement written) delivery),
   branch "1154-book-entry-substitutes-for-writing-of-letter-assignment" [entryInsteadSource] m.securedClaim
      "Eintragung dieser Abtretung ersetzt das Schriftformerfordernis. Die Briefübergabe ist gesondert zu prüfen."
      (.all [letter, f.entry]) entry,
   branch "1154-letter-assignment-by-entry-and-delivery" [entryInsteadSource, deliverySource, transitionSource] m.securedClaim
      "Abtretung und Übergang der zugehörigen Briefhypothek sind spätestens mit den belegten Voraussetzungen des Eintragungswegs eingetreten."
      (.all [ordinary, f.entry, f.deliveryGuard]) (latest (latest a.agreement entry) delivery),
   branch "1154-letter-assignment-under-delivery-presumption"
      [writingSource, deliverySource, MortgageEstablishmentAndScope.possessionPresumptionSource, transitionSource] m.securedClaim
      "Die Abtretung der Forderung und der Übergang der Briefhypothek sind unter der widerleglichen Übergabevermutung gestützt. Ein genaues Übergabedatum folgt daraus nicht."
      f.transferUnderPresumption]

inductive BookObstruction where
  | noRelevantRestriction
  | restriction (application : Record LandRegisterTransactions.RegisterApplication)
      (event : Record LandRegisterTransactions.RestrictionEvent) (cancelledBeforeRestriction : Evidence)
  | unknown | disputed
  deriving Repr

structure BookAssignment where
  base : AssignmentBase
  transaction : LandRegisterTransactions.AgreementFacts
  possibleRestriction : BookObstruction := .unknown
  deriving Repr

private def BookAssignment.factsBound (f : BookAssignment) : Guard :=
  let a := f.base
  let m := a.security.mortgage
  let r := f.transaction
  let refs := [bookTransferSource]
  let time := match m.asOf.tick?, asTick a.agreement, r.agreement.selected with
    | some assessed, some agreed, some record =>
      .check "Bewertungszeitpunkte und konkrete Einigung des Abtretungsvertrags sind identisch"
        (r.matter.asOf == assessed && record.observation.atTime == agreed)
    | _, _, _ => gap "Tatsächliche Einigung der Buchhypothek und Bewertungszeitpunkt sind zuzuordnen" refs
  .all [.check "Dingliche Einigung und Registerakte betreffen die identische Abtretung, Hypothek, Gläubiger und dasselbe Amt"
      (r.matter.id == a.id && r.matter.parcel == m.land.id && r.matter.registry == a.registry &&
        r.matter.holder == m.creditor && r.matter.other == a.newCreditor && r.operation == .transferRight m.id),
    time,
    premise "Erteilung des Hypothekenbriefs ist im Übertragungszeitpunkt ausgeschlossen"
      (match a.letter with
        | .book excluded => excluded
        | .letter .. => .no
        | .unknown => .unknown | .disputed => .disputed) refs]

private def BookAssignment.restrictionGuard (f : BookAssignment) : Guard :=
  let refs := [bookTransferSource, LandRegisterTransactions.restrictionSource]
  match f.possibleRestriction with
  | .noRelevantRestriction => .top
  | .restriction app event cancelled =>
    LandRegisterTransactions.dispositionProtectionGuard ⟨.bilateral f.transaction, app, event, cancelled⟩
  | .unknown => gap "Einschlägige Verfügungsbeschränkung oder Schutz nach § 878" refs
  | .disputed => premise "Einschlägige Verfügungsbeschränkung ist streitig" .disputed refs

def bookTransferRule (f : BookAssignment) : Branch String :=
  let m := f.base.security.mortgage
  let checked := LandRegisterTransactions.concurrenceRule f.transaction
  ⟨"1154-claim-and-book-mortgage-transfer-with-agreement-and-entry", [bookTransferSource, transitionSource, LandRegisterTransactions.agreementSource],
    m.securedClaim, "Die Abtretung und der akzessorische Übergang der Buchhypothek sind durch Einigung und Eintragung belegt.",
    .all [f.base.underlyingAgreement, f.factsBound, checked.guard, f.restrictionGuard], checked.eventAt⟩

def bookRestrictionRule (f : BookAssignment) : Branch String :=
  let observed := match f.possibleRestriction with
    | .restriction app event cancelled =>
      LandRegisterTransactions.dispositionProtectionRule ⟨.bilateral f.transaction, app, event, cancelled⟩
    | .noRelevantRestriction => branch "1154-book-protection-of-already-binding-disposition" [] f.base.id
        "Eine für den Schutz nach § 878 einschlägige nachträgliche Verfügungsbeschränkung liegt im geprüften Umfang nicht vor." .bottom
    | .unknown | .disputed => branch "1154-book-protection-of-already-binding-disposition" [] f.base.id
        "Ob die Erklärung gegenüber einer späteren Verfügungsbeschränkung nach § 878 geschützt ist, bleibt zu prüfen." f.restrictionGuard
  { observed with
    id := "1154-book-protection-of-already-binding-disposition"
    sources := [bookTransferSource, LandRegisterTransactions.restrictionSource]
    guard := .all [f.base.scope, f.factsBound, observed.guard] }

structure CertificationRequest where
  id : String
  assignment : String
  claim : String
  declaredBy : String
  requestedBy : String
  declaration : String
  atTime : Observation := .unknown
  specificallyRequestsPublicAuthentication : Evidence := .unknown
  retainsRightUnderThisTransfer : Evidence := .unknown
  deriving Repr

def certificationRule (f : LetterAssignment) (r : CertificationRequest) : Branch String :=
  let a := f.base
  let m := a.security.mortgage
  let refs := [certificationSource]
  let matchesWriting := match f.writing with
    | some w => .all [w.guard a, .check "Beglaubigungsverlangen nennt die konkrete Abtretungserklärung" (w.id == r.declaration),
        order w.atTime r.atTime refs]
    | none => gap "Zu beglaubigende Erklärung muss der Abtretung zugeordnet werden" refs
  branch "1154-assignor-must-publicly-authenticate-on-request-at-own-expense" refs r.declaration
    "Der bisherige Gläubiger hat die bezeichnete Erklärung auf das Verlangen des neuen Gläubigers auf eigene Kosten öffentlich beglaubigen zu lassen."
    (.all [a.scope, a.letterMode,
      .check "Verlangen betrifft exakt diese Abtretung und die bisherigen und neuen Gläubiger"
        (!r.id.isEmpty && !r.declaration.isEmpty && r.assignment == a.id && r.claim == m.securedClaim &&
         r.declaredBy == m.creditor && r.requestedBy == a.newCreditor),
      r.atTime.seen m.asOf "Neuer Gläubiger verlangt öffentliche Beglaubigung" refs,
      premise "Das zugegangene Verlangen richtet sich auf öffentliche Beglaubigung dieser Erklärung"
        r.specificallyRequestsPublicAuthentication refs,
      premise "Der Verlangende ist im Zeitpunkt des Verlangens nachweislich neuer Gläubiger aus diesem Vorgang"
        r.retainsRightUnderThisTransfer refs, matchesWriting]) r.atTime

inductive LinkKind where
  | certifiedAssignment (publiclyCertifiedDeclaration : Evidence)
  | courtTransferOrder (authenticApplicableOrder : Evidence)
  | certifiedStatutoryAcknowledgment (publiclyCertified : Evidence) (declaresExactTransferByOperationOfLaw : Evidence)
      (declaredAt : Observation := .unknown)
  | other | unknown | disputed
  deriving Repr

structure TransferLink where
  document : String
  mortgage : String
  land : String
  claim : String
  paper : String
  fromCreditor : String
  toCreditor : String
  representsEvent : Observation := .unknown
  issued : Observation := .unknown
  kind : LinkKind := .unknown
  deriving Repr

structure CertificateChain where
  mortgage : MortgageRef
  registry : String
  paper : String
  anchor : LandRegisterPresumptions.BookSnapshot
  initialCreditor : String
  holder : String
  reviewAt : Moment
  kind : ReceivableKind := .unknown
  possessesGenuineRelevantLetter : Evidence := .unknown
  relatesToExactClaimAndMortgage : Evidence := .unknown
  decisiveChainReviewed : Evidence := .unknown
  items : List TransferLink
  deriving Repr

private def TransferLink.sameRight (e : TransferLink) (c : CertificateChain) : Bool :=
  !e.document.isEmpty && e.mortgage == c.mortgage.id && e.land == c.mortgage.land.id &&
    e.claim == c.mortgage.securedClaim && e.paper == c.paper &&
    !e.fromCreditor.isEmpty && !e.toCreditor.isEmpty && e.toCreditor != e.fromCreditor

private def TransferLink.matches (e : TransferLink) (c : CertificateChain) (expectFrom : String) : Bool :=
  e.sameRight c && e.fromCreditor == expectFrom

private def TransferLink.kindGuard (e : TransferLink) : Guard :=
  match e.kind with
  | .certifiedAssignment good => premise "Die tatsächlich geprüfte Urkunde ist eine öffentlich beglaubigte Abtretungserklärung"
      good [chainSource]
  | .courtTransferOrder good => premise "Diese Urkunde ist ein gerichtlich erlassener Überweisungsbeschluss über die bezeichnete Forderung"
      good [courtLinkSource]
  | .certifiedStatutoryAcknowledgment certified represents declaredAt => .all [
      premise "Anerkenntnisurkunde ist öffentlich beglaubigt" certified [statutoryLinkSource],
      premise "Urkunde betrifft das Anerkenntnis des konkret bezeichneten gesetzlichen Forderungsübergangs"
        represents [statutoryLinkSource],
      order e.representsEvent declaredAt [statutoryLinkSource],
      order declaredAt e.issued [statutoryLinkSource]]
  | .other => .bottom
  | .unknown => gap "Qualifizierende Urkundenform und Formbeleg dieses Kettenglieds" [chainSource]
  | .disputed => premise "Urkundenform dieses Kettenglieds ist streitig" .disputed [chainSource]

private def TransferLink.documentGuard (e : TransferLink) (c : CertificateChain)
    (previous : Option Observation) : Guard :=
  let refs := [chainSource]
  .all [e.issued.seen c.reviewAt "Die maßgebliche Urkunde liegt bei der Vertrauensprüfung vor" refs,
    e.representsEvent.seen c.reviewAt "Der in der Urkunde bezeichnete Vorgang liegt spätestens im Prüfzeitpunkt" refs,
    match previous with
    | some earlier => order earlier e.representsEvent refs
    | none => .top,
    e.kindGuard]

private def CertificateChain.walk (c : CertificateChain) (start : String) (previous : Option Observation) :
    List TransferLink → Guard
  | [] => .check "Der letzte dokumentierte Gläubiger ist der Besitzer des relevanten Briefes" (start == c.holder)
  | step :: rest => .all [
      .check "Urkunde gehört zu demselben Brief und setzt beim bisherigen Gläubiger der Kette an" (step.matches c start),
      step.documentGuard c previous, c.walk step.toCreditor (some step.representsEvent) rest]

/-- Identität des dokumentierten Gegenstands und Anschluss der Personen
    bei jedem Glied, einschließlich des Kettenendes. -/
def CertificateChain.linksToHolder (c : CertificateChain) (start : String) : List TransferLink → Prop
  | [] => start = c.holder
  | step :: rest => step.matches c start = true ∧ c.linksToHolder step.toCreditor rest

private theorem certificateWalkSound (c : CertificateChain) (start : String)
    (previous : Option Observation) (steps : List TransferLink)
    (supported : (c.walk start previous steps).Holds true) : c.linksToHolder start steps := by
  induction steps generalizing start previous with
  | nil =>
    simpa [CertificateChain.walk, CertificateChain.linksToHolder, Guard.check, Guard.Holds] using supported
  | cons step rest ih =>
    simp only [CertificateChain.walk, CertificateChain.linksToHolder, Guard.all, Guard.Holds, if_true] at supported ⊢
    exact ⟨by simpa [Guard.check, Guard.Holds] using supported.1,
      ih step.toCreditor (some step.representsEvent) supported.2.2⟩

private def CertificateChain.subject (c : CertificateChain) : LandRegisterPresumptions.Subject :=
  .landRight c.mortgage.land.id c.mortgage.id

private def CertificateChain.snapshotGuard (c : CertificateChain) : Guard :=
  let refs := [chainSource]
  match c.reviewAt.tick? with
  | none => gap "Gemeinsame Kalenderzeit und Grundbuchzeit für die Urkundenprüfung" refs
  | some time => .all [
      .check "Der Registerausgangspunkt erfasst dieselbe Hypothek auf demselben Grundstück im bezeichneten Amt"
        (c.anchor.subject == c.subject && c.anchor.registry == c.registry),
      c.anchor.guard time chainSource,
      premise "Ausgangspunkt ist der für genau dieses Recht im Grundbuch eingetragene Gläubiger"
        (c.anchor.state.holderIs c.initialCreditor) refs]

private def CertificateChain.initial (c : CertificateChain) : Guard :=
  let refs := [chainSource]
  .all [c.mortgage.guard,
    .check "Hypothekenbrief, Amt, Ausgangsgläubiger und Besitzer sind konkret bestimmt"
      (!c.paper.isEmpty && !c.registry.isEmpty && !c.initialCreditor.isEmpty && !c.holder.isEmpty),
    .check "Urkundenprüfung liegt innerhalb des bis zur Bewertung erfassten Zeitraums"
      (c.reviewAt.noLaterThan c.mortgage.asOf),
    premise "Die bezeichnete Person besitzt beim konkreten Bezugsvorgang den maßgeblichen Originalbrief"
      c.possessesGenuineRelevantLetter refs,
    premise "Brief und geprüfte Kette betreffen die identische, rechtlich maßgebliche Forderungs- und Hypothekenposition"
      c.relatesToExactClaimAndMortgage refs,
    premise "Forderungsausschnitt fällt sachlich unter die Hypothekenordnung, in der diese Brieflegitimation einschlägig ist"
      c.kind.transferRegime refs,
    c.snapshotGuard]

def CertificateChain.establishesAppearance (c : CertificateChain) : Guard :=
  let refs := [chainSource]
  .all [c.initial,
    premise "Eine für den konkreten Inhaber relevante nicht leere Urkundenreihe ist erfasst"
      (if c.items.isEmpty then
        match c.decisiveChainReviewed with | .yes => .no | .disputed => .disputed | _ => .unknown
      else
        match c.decisiveChainReviewed with | .no => .unknown | other => other) refs,
    .check "Die in der Reihe ausgewerteten einzelnen Erklärungen sind eindeutig bezeichnet"
      ((c.items.map (·.document)).eraseDups.length == c.items.length),
    c.walk c.initialCreditor none c.items]

theorem supportedChainHasContinuousDocumentedConnections (c : CertificateChain)
    (supported : c.establishesAppearance.established = true) :
    c.linksToHolder c.initialCreditor c.items := by
  have semantics := (Guard.established_iff c.establishesAppearance true).mp supported
  simp only [CertificateChain.establishesAppearance, Guard.all, Guard.Holds, if_true] at semantics
  exact certificateWalkSound c c.initialCreditor none c.items semantics.2.2.2

def certificateChainRules (c : CertificateChain) : List (Branch String) :=
  [branch "1155-certificate-holder-has-as-if-register-position" [chainSource] c.paper
    "Die zusammenhängende Reihe trägt für die bezeichnete Rechtsposition die entsprechende Anwendung der Wirkungen der §§ 891 bis 899 zugunsten beziehungsweise im Verhältnis zum Briefbesitzer."
    c.establishesAppearance (.occurred c.reviewAt)] ++
  (c.items.filterMap fun e =>
    let candidate := match e.kind with
      | .courtTransferOrder _ => some ("1155-court-assignment-order-is-equivalent", courtLinkSource)
      | .certifiedStatutoryAcknowledgment .. => some ("1155-notarized-acknowledgment-is-equivalent", statutoryLinkSource)
      | _ => none
    candidate.map fun (id, ref) => branch id [ref] e.document
      "Dieses ordnungsgemäß zugeordnete Kettenglied ist einer öffentlich beglaubigten Abtretungserklärung gleichgestellt."
      (.all [c.mortgage.guard, .check "Gleichgestellte Urkunde und bezeichnete Position sind eindeutig" (e.sameRight c),
        .check "Die Prüfung der Urkunde liegt innerhalb des Bewertungszeitraums" (c.reviewAt.noLaterThan c.mortgage.asOf),
        e.documentGuard c none]) (.occurred c.reviewAt))

/-- Diese nur intern verwendete Kopie hat die nach § 1155 gleichgestellte
    Inhaberposition. Der wirkliche Grundbuchauszug bleibt im Kettenbeleg. -/
private def CertificateChain.asIfRegistered (c : CertificateChain) : LandRegisterPresumptions.BookSnapshot :=
  { c.anchor with state := .entered c.holder (match c.anchor.state with | .entered _ content => content | _ => "") }

private def CertificateChain.wrap (c : CertificateChain) (qualifies : Guard) (b : Branch String) : Branch String :=
  { b with
    sources := chainSource :: b.sources
    outcome := "Bei Anwendung der belegten Brief- und Urkundenlegitimation gilt folgender Befund. " ++ b.outcome
    guard := .all [c.establishesAppearance, qualifies, b.guard] }

def chainPresumptionRules (c : CertificateChain)
    (rebuttal : Option (LandRegisterPresumptions.MaterialPosition × Evidence) := none) : List (Branch String) :=
  let b := c.asIfRegistered
  let t := c.reviewAt.tick?.getD b.stateAt
  let counter := match rebuttal with
    | some (p, proved) => [LandRegisterPresumptions.rebuttedPresumptionRule b p proved t]
    | none => []
  ((LandRegisterPresumptions.registeredPresumptionRule b t) :: counter).map (c.wrap .top)

structure PaperRelianceFacts where
  paper : String
  mortgage : String
  assessedAt : Tick
  apparentRelevantInaccuracy : Evidence := .unknown
  apparentRelevantObjection : Evidence := .unknown
  relianceAgainst1158OwnerDefense : Evidence := .unknown
  deriving Repr

inductive ChainTrustUse where
  | acquisition (fromCreditor : String) (record : LandRegisterPresumptions.Acquisition)
  | performance (record : LandRegisterPresumptions.PerformanceCase)
  | disposition (record : LandRegisterPresumptions.OtherDisposition)
  deriving Repr

private def CertificateChain.matchesOriginalSnapshot (c : CertificateChain)
    (b : LandRegisterPresumptions.BookSnapshot) (time : Tick) : Bool :=
  b.registry == c.registry && b.subject == c.subject && b.stateAt == time &&
    match b.state, c.anchor.state with
    | .entered holder content, .entered original originalContent => holder == original && content == originalContent
    | _, _ => false

private def CertificateChain.relianceScope (c : CertificateChain) (u : LandRegisterPresumptions.Reliance) : Guard :=
  let refs := [chainSource]
  match c.reviewAt.tick?, c.mortgage.asOf.tick? with
  | some review, some asOf => .check "Vertrauensvorgang, belegte Kette und Originalbuchstand betreffen dieselbe Zeit und Rechtsposition"
      (u.completion.atTime == review && u.asOf == asOf && c.matchesOriginalSnapshot u.book review)
  | _, _ => gap "Gemeinsame Zeitachse von Urkundenlegitimation und Vertrauensvorgang" refs

private def CertificateChain.paperProtection (c : CertificateChain) (u : LandRegisterPresumptions.Reliance)
    (p : PaperRelianceFacts) : Guard :=
  let incorrect := MortgageDefensesAndRegister.letterIncorrectSource
  let objection := MortgageDefensesAndRegister.letterObjectionSource
  let protectedAccessoryDefense := match c.kind with
    | .ongoingAccessory .yes => premise "Die Berufung auf öffentlichen Glauben trifft eine nach § 1158 geschützte Eigentümereinwendung"
        p.relianceAgainst1158OwnerDefense [chainSource]
    | .ongoingAccessory .unknown | .ongoingAccessory .disputed =>
      .all [premise "Reichweite des zeitlichen Sondertatbestands des § 1158 ist offen oder streitig"
          (match c.kind with | .ongoingAccessory e => e | _ => .unknown) [chainSource],
        premise "Berufung auf öffentlichen Glauben wird dieser Eigentümereinwendung entgegengehalten"
          p.relianceAgainst1158OwnerDefense [chainSource]]
    | _ => .bottom
  .all [.check "Sichtbare Briefbefunde betreffen denselben Brief, Recht und Vollendungszeitpunkt"
      (p.paper == c.paper && p.mortgage == c.mortgage.id && p.assessedAt == u.completion.atTime),
    .deny (premise "Die konkrete Unrichtigkeit geht aus diesem Brief oder Vermerk hervor"
      p.apparentRelevantInaccuracy [incorrect]),
    .deny (premise "Für diese Position weist der Brief oder sein Vermerk einen gleichgestellten Widerspruch aus"
      p.apparentRelevantObjection [objection]),
    .deny protectedAccessoryDefense]

private def CertificateChain.acquisitionPosition (c : CertificateChain) (transferor : String)
    (a : LandRegisterPresumptions.Acquisition) : Guard :=
  .check "Erwerb erfolgt von der Person der Urkundenlegitimation und an diesem Hypothekenrecht"
    (transferor == c.holder && transferor != a.reliance.person && match a.acquired with
      | .landRight land hyp => land == c.mortgage.land.id && hyp == c.mortgage.id
      | .rightOnLandRight land hyp _ => land == c.mortgage.land.id && hyp == c.mortgage.id
      | _ => false)

def chainRelianceRules (c : CertificateChain) (use : ChainTrustUse) (paper : PaperRelianceFacts) : List (Branch String) :=
  let evidence := c.asIfRegistered
  let checkScope (u : LandRegisterPresumptions.Reliance) (specific : Guard) :=
    Guard.all [c.relianceScope u, c.paperProtection u paper, specific]
  match use with
  | .acquisition transferor a =>
    let u := a.reliance
    let routed := { a with reliance := { u with book := evidence } }
    let bound := c.acquisitionPosition transferor a
    [c.wrap (checkScope u bound) (LandRegisterPresumptions.acquisitionGoodFaithRule routed),
     c.wrap (.all [c.relianceScope u, bound]) (LandRegisterPresumptions.objectionExceptionRule routed),
     c.wrap (.all [c.relianceScope u, bound]) (LandRegisterPresumptions.knowledgeExceptionRule routed)]
  | .performance p =>
    let u := p.reliance
    let routed := { p with reliance := { u with book := evidence } }
    let bound := Guard.check "Auf dieses Hypothekenrecht bezogene Leistung an den Briefbesitzer"
      (p.recipient == c.holder && p.recipient != u.person)
    [c.wrap (checkScope u bound) (LandRegisterPresumptions.performanceGoodFaithRule routed)]
  | .disposition d =>
    let u := d.reliance
    let routed := { d with reliance := { u with book := evidence } }
    let bound := Guard.check "Verfügungsgeschäft findet mit dem konkret durch die Briefkette ausgewiesenen Besitzer statt"
      (d.registeredParty == c.holder)
    [c.wrap (checkScope u bound) (LandRegisterPresumptions.otherDispositionGoodFaithRule routed)]

def chainAcquisitionRestrictionRules (c : CertificateChain) (transferor : String)
    (r : LandRegisterPresumptions.RestrictionCase) : List (Branch String) :=
  let a := r.acquisition
  let u := a.reliance
  let routed := { r with acquisition := { a with reliance := { u with book := c.asIfRegistered } } }
  let scope := Guard.all [c.relianceScope u, c.acquisitionPosition transferor a]
  [c.wrap scope (LandRegisterPresumptions.restrictiveEffectRule routed),
   c.wrap scope (LandRegisterPresumptions.hiddenRestrictionRule routed)]

def chainAnalogueRestrictionRules (c : CertificateChain) (r : LandRegisterPresumptions.AnalogueRestriction) : List (Branch String) :=
  let (u, holder, routed) := match r.transaction with
    | .payment p =>
      (p.reliance, p.recipient, LandRegisterPresumptions.AnalogueUse.payment
        { p with reliance := { p.reliance with book := c.asIfRegistered } })
    | .otherDisposition d =>
      (d.reliance, d.registeredParty, .otherDisposition { d with reliance := { d.reliance with book := c.asIfRegistered } })
  let scope := Guard.all [c.relianceScope u, .check "Beteiligter entspricht genau dem Briefbesitzer dieser Kette"
    (holder == c.holder && holder != u.person)]
  [true, false].map fun effective =>
    c.wrap scope (LandRegisterPresumptions.analogueRestrictionRule { r with transaction := routed } effective)

private def CertificateChain.correctionScope (c : CertificateChain) (b : LandRegisterPresumptions.BookSnapshot)
    (asOf : Tick) : Guard :=
  let refs := [chainSource]
  match c.reviewAt.tick? with
  | some t => .check "Berichtigungsdossier und Kette betreffen genau dieselbe Situation im Buch"
      (asOf == t && c.matchesOriginalSnapshot b t)
  | none => gap "Zeitbezug der Grundbuchkorrektur zur konkret geprüften Urkundenkette" refs

private def CertificateChain.planScope (c : CertificateChain) (p : LandRegisterCorrection.CorrectionPlan) : Guard :=
  .check "Berichtigung betrifft dieselbe Hypothek und dasselbe Amt" (p.subject == c.subject && p.registry == c.registry)

def chainCorrectionRules (c : CertificateChain) (use : CorrectionUse) : List (Branch String) :=
  let rewrite (r : LandRegisterPresumptions.CorrectionCase) :=
    { r with book := c.asIfRegistered }
  let correct r := c.correctionScope r.book r.asOf
  match use with
  | .consent r => [c.wrap (correct r) (LandRegisterPresumptions.correctionClaimRule (rewrite r))]
  | .priorEntry p => [c.wrap (correct p.correction)
      (LandRegisterCorrection.preEntryDutyRule { p with correction := rewrite p.correction })]
  | .certificate b => [c.wrap (.all [c.planScope b.plan,
      .check "Vorlage betrifft den Brief der Kette und deren Besitzer im gemeinsamen Prüfzeitpunkt"
        (b.certificate == c.paper && b.possessor == c.holder && some b.asOf == c.reviewAt.tick?)])
      (LandRegisterCorrection.presentationClaimRule b)]
  | .costs costs => [c.wrap (c.planScope costs.plan) (LandRegisterCorrection.defaultCostRule costs),
      c.wrap (c.planScope costs.plan) (LandRegisterCorrection.alternateCostRule costs)]
  | .limitation route =>
    let (guard, routed) := match route with
      | .consent r => (correct r, LandRegisterCorrection.CorrectionDemand.consent (rewrite r))
      | .priorEntry p => (correct p.correction, .priorEntry { p with correction := rewrite p.correction })
      | .presentation b => (Guard.all [c.planScope b.plan,
            .check "Unverjährbare Briefvorlage betrifft denselben Brief, Besitzer und Bezugspunkt"
              (b.certificate == c.paper && b.possessor == c.holder && some b.asOf == c.reviewAt.tick?)], .presentation b)
    [c.wrap guard (LandRegisterCorrection.correctionUnprescribableRule routed)]
  | .objection o =>
    let routed := { o with correction := rewrite o.correction }
    let scope := correct o.correction
    [LandRegisterCorrection.objectionOptionRule routed, LandRegisterCorrection.objectionOrderRule routed,
     LandRegisterCorrection.objectionAuthorizationRule routed, LandRegisterCorrection.objectionDangerExemptionRule routed,
     LandRegisterCorrection.registeredObjectionRule routed].map (c.wrap scope)

inductive OwnerRelationKind where
  | ownerAgainstHypothec
  | debtorAgainstPersonalClaim
  | unknown | disputed
  deriving Repr

structure AfterAssignment where
  assignment : String
  current : ActiveSecurity
  formerCreditor : String
  registry : String
  transferred : Observation := .unknown
  involvesEffectiveTransitionOfThisHypothec : Evidence := .unknown
  regime : MortgageRegime := .unknown
  kind : ReceivableKind := .unknown
  legalRelation : OwnerRelationKind := .unknown
  deriving Repr

def AfterAssignment.ownerRelation (a : AfterAssignment) : Guard :=
  let m := a.current.mortgage
  let refs := [noGeneralProtectionSource, terminationKeepsEffectSource]
  .all [a.current.guard,
    .check "Betrachtet werden der Wechsel des bezeichneten Gläubigers und das konkrete Grundbuchamt"
      (!a.assignment.isEmpty && !a.formerCreditor.isEmpty && a.formerCreditor != m.creditor && !a.registry.isEmpty),
    a.transferred.seen m.asOf "Gesicherte Forderung und Hypothekenposition sind nachweislich übergegangen" refs,
    premise "Die wirksame Übertragung betrifft genau die zugeordnete Hypothek und diese Gläubiger"
      a.involvesEffectiveTransitionOfThisHypothec refs,
    premise "Die Vorschrift betrifft die Eigentümerposition gegenüber dem neuen Gläubiger in Ansehung der Hypothek"
      (match a.legalRelation with
        | .ownerAgainstHypothec => .yes | .debtorAgainstPersonalClaim => .no
        | .unknown => .unknown | .disputed => .disputed) refs,
    premise "Die konkret übertragene Hypothek fällt in das Regime, in dem § 1156 anwendbar ist"
      (match a.regime with
        | .ordinary => .yes | .securityMortgage => .no
        | .unknown => .unknown | .disputed => .disputed) refs,
    premise "Anspruchsbestandteil liegt in dem Umfang, für den die Sondergrenzen der §§ 1158–1159 nicht eingreifen"
      a.kind.ownerProtectionExclusion refs]

def disapplicationOfDebtorProtectionRule (a : AfterAssignment) : Branch String :=
  branch "1156-sections-406-408-excluded-from-this-mortgage-owner-relation" [noGeneralProtectionSource]
    a.current.mortgage.id
    "Für dieses Rechtsverhältnis des Eigentümers zum neuen Gläubiger hinsichtlich der Hypothek sind die §§ 406 bis 408 ausgeschlossen."
    a.ownerRelation a.transferred

inductive NoticeReference where
  | receiptTime
  | independentlyDetermined (point : Observation) (legalSignificance : Evidence)
  | unknown | disputed
  deriving Repr

structure TransferKnowledgeAtNotice where
  assignment : String
  party : String
  examinedAt : Moment
  knowsTransferAtReference : Evidence := .unknown
  deriving Repr

structure TransferEntryAtNotice where
  assignment : String
  mortgage : String
  land : String
  newCreditor : String
  registry : String
  examinedAt : Moment
  entryExistsAtReference : Evidence := .unknown
  actualFirstEntry : Observation := .unknown
  deriving Repr

structure NoticeToFormerCreditor where
  assignment : String
  notice : MortgageNotice
  realOwnershipWhenNoticeGiven : Evidence := .unknown
  reference : NoticeReference := .unknown
  knowledge : TransferKnowledgeAtNotice
  registered : TransferEntryAtNotice
  deriving Repr

private def NoticeToFormerCreditor.point (n : NoticeToFormerCreditor) : Observation :=
  match n.reference with
  | .receiptTime => n.notice.received
  | .independentlyDetermined point _ => point
  | .unknown => .unknown | .disputed => .disputed

private def NoticeToFormerCreditor.pointGuard (n : NoticeToFormerCreditor) (a : AfterAssignment) : Guard :=
  let refs := [terminationKeepsEffectSource, terminationExceptionsSource]
  let anchor := match n.reference with
    | .receiptTime => .top
    | .independentlyDetermined _ legally => premise "Maßgeblicher anderer Zeitpunkt der Kündigung ist im konkreten Fall rechtlich beurteilt"
        legally refs
    | .unknown => gap "Rechtlich maßgeblicher Kündigungszeitpunkt" refs
    | .disputed => premise "Rechtlich maßgeblicher Kündigungszeitpunkt ist streitig" .disputed refs
  .all [anchor, n.point.seen a.current.mortgage.asOf "Zeitbezug für Bekanntheit und Eintragung bei der Kündigung" refs,
    order a.transferred n.point refs true, order n.point n.notice.received refs]

private def NoticeToFormerCreditor.ordinaryEffect (n : NoticeToFormerCreditor) (a : AfterAssignment) : Guard :=
  let m := a.current.mortgage
  let refs := [terminationKeepsEffectSource]
  let asIfFormer := { m with owner := n.notice.sender, creditor := a.formerCreditor }
  let original := match n.notice.roles with
    | .ownerToCreditor _ => n.notice.effective ⟨asIfFormer, "", a.regime, n.realOwnershipWhenNoticeGiven⟩
    | .unknown => gap "Kündigung der materiell berechtigten Eigentümerperson" refs
    | .disputed => premise "Eigentümerstellung oder Zuordnung der Erklärung bei der Kündigung ist streitig" .disputed refs
    | _ => .bottom
  .all [a.ownerRelation,
    .check "Eigentümerkündigung ist dieser Übertragung und dem bisherigen Gläubiger zugeordnet"
      (n.assignment == a.assignment && n.notice.recipient == a.formerCreditor && !n.notice.sender.isEmpty),
    n.pointGuard a,
    premise "Der Kündigende hatte die Eigentümerstellung im maßgeblichen Vorgang"
      n.realOwnershipWhenNoticeGiven refs, original]

private def NoticeToFormerCreditor.knownTransfer (n : NoticeToFormerCreditor) (a : AfterAssignment) : Guard :=
  let refs := [terminationExceptionsSource]
  let k := n.knowledge
  match n.point with
  | .occurred relevant =>
    if k.assignment == a.assignment && k.party == n.notice.sender && sameMoment k.examinedAt relevant then
      premise "Genau dieser Eigentümer kannte zum maßgeblichen Kündigungszeitpunkt die konkrete Übertragung"
        k.knowsTransferAtReference refs
    else gap "Kenntnisbeleg muss den betreffenden Eigentümer, die Übertragung und den Kündigungszeitpunkt betreffen" refs
  | .disputed => premise "Kenntniszuordnung zur Kündigung ist streitig" .disputed refs
  | _ => gap "Kenntnis im maßgeblichen Kündigungszeitpunkt" refs

private def NoticeToFormerCreditor.enteredTransfer (n : NoticeToFormerCreditor) (a : AfterAssignment) : Guard :=
  let refs := [terminationExceptionsSource]
  let m := a.current.mortgage
  let r := n.registered
  match n.point with
  | .occurred relevant =>
    if r.assignment == a.assignment && r.mortgage == m.id && r.land == m.land.id &&
        r.newCreditor == m.creditor && r.registry == a.registry && sameMoment relevant r.examinedAt then
      match r.entryExistsAtReference, r.actualFirstEntry with
      | .yes, .occurred prior =>
        if prior.noLaterThan relevant then
          premise "Die konkrete Übertragung war im maßgeblichen Kündigungszeitpunkt wirksam eingetragen" .yes refs
        else premise "Behauptete bestehende Eintragung und belegte spätere erstmalige Eintragung widersprechen sich" .disputed refs
      | .yes, .absent =>
        premise "Eine zugleich als vorhanden und ausdrücklich nicht erfolgt erfasste Eintragung ist streitig" .disputed refs
      | .yes, .disputed =>
        premise "Zeitliche Zuordnung der zum Kündigungszeitpunkt behaupteten Eintragung ist streitig" .disputed refs
      | .yes, .unknown => gap "Einschlägiger Eintrag und dessen zeitlicher Bezug zur Kündigung" refs
      | status, _ => premise "Genau diese Übertragung war im maßgeblichen Kündigungszeitpunkt wirksam eingetragen" status refs
    else gap "Eintragungsbeleg muss die Übertragung und den maßgeblichen Kündigungszeitpunkt betreffen" refs
  | .disputed => premise "Eintragungsstatus bei der maßgeblichen Kündigung ist streitig" .disputed refs
  | _ => gap "Eintragungsstatus bei der maßgeblichen Kündigung" refs

def earlierCreditorNoticeRules (a : AfterAssignment) (n : NoticeToFormerCreditor) : List (Branch String) :=
  let basis := n.ordinaryEffect a
  let knows := n.knownTransfer a
  let entered := n.enteredTransfer a
  [branch "1156-assignee-must-respect-owners-notice-to-former-creditor" [terminationKeepsEffectSource] n.notice.id
      "Der neue Gläubiger muss die bezeichnete Eigentümerkündigung gegenüber dem früheren Gläubiger gegen sich gelten lassen."
      (.all [basis, .deny knows, .deny entered]) n.notice.received,
   branch "1156-knowledge-of-transfer-precludes-special-notice-protection" [terminationExceptionsSource] n.notice.id
      "Positive Kenntnis des Eigentümers von der Übertragung im maßgeblichen Zeitpunkt sperrt die Bindung des neuen Gläubigers über § 1156."
      (.all [basis, knows]) n.point,
   branch "1156-registered-transfer-precludes-special-notice-protection" [terminationExceptionsSource] n.notice.id
      "Eintragung der Übertragung im maßgeblichen Zeitpunkt sperrt die Bindung des neuen Gläubigers über § 1156."
      (.all [basis, entered]) n.point]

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
private def occurrence (label : String) (m : Moment) : Occurrence := ⟨label, m.tick?.getD 0, .yes⟩
private def recorded (a : α) : Record α := ⟨some a, .yes⟩
private def money (cents : Nat) : Money := ⟨cents, "EUR-Cent"⟩

private def m : MortgageRef := ⟨"Hypothek M", ⟨"Grundstück P", .land⟩, "Olga", "Gläubiger Gabriel",
  "Forderung F", .yes, day 9 10⟩
private def security : ActiveSecurity := ⟨m, happened 1 3, .yes, .yes⟩
private def originalLetter : LetterForm := .letter "Hypothekenbrief B" (happened 1 5) .yes
private def division : Division := ⟨"Teilung T", security, happened 2 1, .yes, money 10000,
  [⟨"Forderung F1", "Hypothek M1", money 6000, .yes⟩, ⟨"Forderung F2", "Hypothek M2", money 4000, .yes⟩], .yes, originalLetter⟩
private def ranking : InternalRankChange := ⟨"Binnenrang R", division.id, m.land.id, "Hypothek M1", "Forderung F1",
  "Hypothek M2", "Forderung F2", happened 3 2, .yes, .yes⟩
private def partialBrief : PartialCertificate := ⟨"Teilbriefvorgang P", division.id, m.land.id, ranking.yieldingClaim, ranking.yieldingMortgage,
  "Hypothekenbrief B", "Teilbrief B1", happened 3 4, .yes, .yes⟩

private def assignment : AssignmentBase := ⟨"Abtretung A", security, "Grundbuchamt G", "Neue Gläubigerin Nora",
  .principal, originalLetter, happened 3 12, .ordinaryClaimTransfer, .yes, .yes⟩
private def written : AssignmentWriting := ⟨"Schriftstück S", assignment.id, m.securedClaim, m.creditor, happened 3 12, .yes, .yes⟩
private def entered : AssignmentEntry := ⟨"Eintragung E", assignment.id, m.securedClaim, m.id, m.land.id, assignment.registry,
  assignment.newCreditor, happened 4 1, .yes⟩
private def delivery : DeliveryRecord := ⟨assignment.id, m.id, m.land.id, "Hypothekenbrief B", m.creditor, assignment.newCreditor,
  happened 3 15, .yes, .physical .yes⟩
private def viaPossession : DeliveryPresumption := ⟨m.id, delivery.paper, assignment.newCreditor, happened 4 3, .yes, .no⟩
private def verified : LetterAssignment := ⟨assignment, some written, none, some delivery, none⟩
private def registerInstead : LetterAssignment := ⟨assignment, none, some entered, some delivery, none⟩
private def presumedDelivery : LetterAssignment := ⟨assignment, some written, none, none, some viaPossession⟩
private def certificateRequest : CertificationRequest := ⟨"Beglaubigungsverlangen V", assignment.id, m.securedClaim, m.creditor,
  assignment.newCreditor, written.id, happened 4 9, .yes, .yes⟩
private def priorTransfer : EstablishedClaimTransfer := ⟨m.securedClaim, m.id, m.creditor, assignment.newCreditor,
  "Forderungsübergang durch festgestellten gesetzlichen Ablösungstatbestand", happened 4 6, .yes, .yes⟩

private def bookMatter : LandRegisterTransactions.Matter := ⟨assignment.id, m.land.id, m.creditor, assignment.newCreditor,
  assignment.registry, .yes, m.asOf.tick?.getD 0⟩
private def bookDeal : LandRegisterTransactions.AgreementFacts := {
  matter := bookMatter
  operation := .transferRight m.id
  agreement := recorded ⟨occurrence "Einigung" (day 3 12), assignment.id, .transferRight m.id, m.creditor, assignment.newCreditor, .yes, .yes⟩
  registration := recorded ⟨occurrence "Buchhypothekenabtretung" (day 4 1), assignment.id, assignment.registry, .entry, .yes⟩
  formEvidence := [⟨occurrence "Notarielle Beurkundung" (day 3 12), assignment.id, .notarized, assignment.registry,
    m.creditor, assignment.newCreditor, .yes⟩]
  formsComplete := .yes
  statuteOtherwiseProvides := .no
  agreementContinuingAtCompletion := .yes }
private def bookTransfer : BookAssignment := ⟨{ assignment with letter := .book .yes }, bookDeal, .noRelevantRestriction⟩
private def bookApplication : LandRegisterTransactions.RegisterApplication :=
  ⟨occurrence "Eintragungsantrag" (day 3 14), assignment.id, assignment.registry, .entry, .yes⟩
private def bookRestriction : LandRegisterTransactions.RestrictionEvent :=
  ⟨occurrence "Verfügungsbeschränkung" (day 3 16), assignment.id, m.creditor, .yes⟩
private def protectedBookTransfer : BookAssignment := { bookTransfer with
  possibleRestriction := .restriction (recorded bookApplication) (recorded bookRestriction) .no }
private def restrictedBeforeApplication : BookAssignment := { protectedBookTransfer with
  possibleRestriction := .restriction
    (recorded { bookApplication with observation := occurrence "Später Antrag" (day 3 18) }) (recorded bookRestriction) .no }

private def gSubject : LandRegisterPresumptions.Subject := .landRight m.land.id m.id
private def snapshot : LandRegisterPresumptions.BookSnapshot :=
  ⟨gSubject, assignment.registry, occurrence "Aktueller Buchstand" (day 5 6), (day 5 6).tick?.getD 0,
    .entered m.creditor "Hypothek laut Grundbuch", .yes⟩
private def link1 : TransferLink := ⟨"Beglaubigte Erklärung A-B", m.id, m.land.id, m.securedClaim, delivery.paper,
  m.creditor, "Benjamin", happened 4 1, happened 4 4, .certifiedAssignment .yes⟩
private def link2 : TransferLink := ⟨"Überweisungsbeschluss B-C", m.id, m.land.id, m.securedClaim, delivery.paper,
  link1.toCreditor, "Cora", happened 4 8, happened 4 8, .courtTransferOrder .yes⟩
private def link3 : TransferLink := ⟨"Beglaubigtes Anerkenntnis C-D", m.id, m.land.id, m.securedClaim, delivery.paper,
  link2.toCreditor, "Dora", happened 4 10, happened 4 14, .certifiedStatutoryAcknowledgment .yes .yes (happened 4 12)⟩
private def cleanChain : CertificateChain := ⟨m, assignment.registry, delivery.paper, snapshot, m.creditor, link3.toCreditor,
  day 5 6, .principal, .yes, .yes, .yes, [link1, link2, link3]⟩
private def brokenChain : CertificateChain := { cleanChain with items := [link1, link3] }
private def lateLink : CertificateChain := { cleanChain with
  items := [link1, link2, { link3 with issued := happened 5 20 }] }
private def acknowledgmentBeforeLegalTransfer : CertificateChain := { cleanChain with
  items := [link1, link2, { link3 with kind := .certifiedStatutoryAcknowledgment .yes .yes (happened 4 9) }] }
private def earlierAuthenticationOfAssignment : CertificateChain := { cleanChain with
  items := [{ link1 with issued := happened 3 30 }, link2, link3] }
private def trust : LandRegisterPresumptions.Reliance := ⟨"Drittgeschäft T", "Timo", snapshot, occurrence "Vollendung" (day 5 6),
  .yes, ⟨none, .yes⟩, [⟨gSubject, "Timo", .inaccuracy, snapshot.stateAt, .no⟩], m.asOf.tick?.getD 0⟩
private def attemptedAcquisition : LandRegisterPresumptions.Acquisition := ⟨trust, gSubject,
  .legalTransaction, .withoutRegistration, .yes, .yes, .yes⟩
private def cleanPaper : PaperRelianceFacts := ⟨cleanChain.paper, m.id, snapshot.stateAt, .no, .no, .no⟩
private def recordedObjection : LandRegisterPresumptions.ObjectionEntry :=
  ⟨gSubject, assignment.registry, occurrence "Widerspruch" (day 5 2), .yes⟩
private def partyPerformance : LandRegisterPresumptions.PerformanceCase := ⟨trust, cleanChain.holder, .yes, .yes⟩
private def thirdDisposition : LandRegisterPresumptions.OtherDisposition := ⟨trust, cleanChain.holder, .withoutRegistration, .yes, .yes, .yes⟩
private def restrictionSubject : LandRegisterPresumptions.Subject := .restriction m.land.id m.id "Beschränkung R" "Begünstigte U"
private def visibleRestriction : LandRegisterPresumptions.RestrictionCase := ⟨attemptedAcquisition, restrictionSubject, .yes, .yes⟩

private def contraryTitle : LandRegisterPresumptions.MaterialPosition :=
  ⟨gSubject, snapshot.stateAt, .belongs "Tatsächliche Inhaberin Eva" "Hypothek laut Grundbuch", .yes⟩
private def correction : LandRegisterPresumptions.CorrectionCase :=
  ⟨snapshot, contraryTitle, "Tatsächliche Inhaberin Eva", cleanChain.holder, .incorrectlyEnteredRight,
    .yes, .yes, .no, .yes, snapshot.stateAt⟩
private def correctionForOtherEntryContent : LandRegisterPresumptions.CorrectionCase := { correction with
  book := { snapshot with state := .entered m.creditor "Abweichender Inhalt der Eintragung" } }
private def correctionPlan : LandRegisterCorrection.CorrectionPlan :=
  ⟨"Berichtigung B", gSubject, correction.claimant, assignment.registry, .yes⟩
private def correctionCertificate : LandRegisterCorrection.CertificateRequest :=
  ⟨correctionPlan, .mortgage, cleanChain.paper, cleanChain.holder, .yes, .yes, snapshot.stateAt⟩
private def correctionPrior : LandRegisterCorrection.PriorEntryRequest :=
  ⟨correction, correction.claimant, correction.respondent, .landRight m.land.id "Anderes Recht der Betroffenen P",
    occurrence "Voreintragungsverlangen" (day 5 6), .yes, .yes⟩
private def correctionCosts : LandRegisterCorrection.CorrectionCosts :=
  ⟨correctionPlan, correction.claimant, correction.respondent, .requiredDeclaration, .yes, .yes, .noDifferentAllocation⟩
private def objectionInCorrection : LandRegisterCorrection.ObjectionCase := {
  id := "Berichtigungswiderspruch W"
  correction
  entry := recorded ⟨occurrence "Eintragung des Widerspruchs" (day 5 6), "Berichtigungswiderspruch W", gSubject, assignment.registry, .yes⟩
  order := recorded ⟨occurrence "Einstweilige Verfügung" (day 5 6), "Berichtigungswiderspruch W", gSubject, "Az. V", .yes, .no⟩
  correctionBasisContinuesAtEntry := .yes
  asOf := snapshot.stateAt }

private def newSecurity : ActiveSecurity := { security with
  mortgage := { m with creditor := assignment.newCreditor } }
private def newRelation : AfterAssignment := ⟨assignment.id, newSecurity, m.creditor, assignment.registry,
  happened 4 1, .yes, .ordinary, .principal, .ownerAgainstHypothec⟩
private def toOldCreditor : MortgageNotice := ⟨"Kündigung K", m.id, m.securedClaim, m.land.id, m.owner, m.creditor, happened 6 5,
  .ownerToCreditor .yes, .yes, .yes, .yes, .unknown⟩
private def noKnowledge : TransferKnowledgeAtNotice := ⟨assignment.id, m.owner, day 6 5, .no⟩
private def noEntry : TransferEntryAtNotice := ⟨assignment.id, m.id, m.land.id, assignment.newCreditor, assignment.registry,
  day 6 5, .no, happened 6 15⟩
private def protectedNotice : NoticeToFormerCreditor := ⟨assignment.id, toOldCreditor, .yes, .receiptTime, noKnowledge, noEntry⟩
private def noticeWithEarlyRegistration : NoticeToFormerCreditor := { protectedNotice with
  registered := { noEntry with entryExistsAtReference := .yes, actualFirstEntry := happened 6 1 } }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem rankAndPartialCertificatesStayWithinTheirDivision :
    has (rankRules division ranking) "1151-owner-consent-unnecessary-for-relative-ranking-of-parts" = true ∧
    refuted (rankRules division { ranking with advancingMortgage := "Fremde Hypothek N" })
      "1151-owner-consent-unnecessary-for-relative-ranking-of-parts" = true ∧
    refuted (rankRules division { ranking with relationChanged := happened 1 28 }) "1151-confirmed-internal-rank-change" = true ∧
    has (partialLetterRules division partialBrief) "1152-produced-partial-certificate-replaces-old-only-for-this-part" = true ∧
    refuted (partialLetterRules { division with letter := .book .yes } partialBrief)
      "1152-may-produce-certificate-for-this-part" = true ∧
    has (partialLetterRules division { partialBrief with previousLetter := "", produced := .unknown })
      "1152-may-produce-certificate-for-this-part" = true ∧
    refuted (partialLetterRules division { partialBrief with mortgagePart := ranking.advancingMortgage })
      "1152-produced-partial-certificate-replaces-old-only-for-this-part" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem transferOfPrincipalAndMortgageRequiresCoupledPositionAndDistinctLetterElements :
    verified.verifiedTransfer.established = true ∧
    has (letterTransferRules verified) "1154-letter-assignment-by-written-form-and-delivery" = true ∧
    eventFor (letterTransferRules verified) "1154-letter-assignment-by-written-form-and-delivery" = (day 3 15).tick? ∧
    has (letterTransferRules registerInstead) "1154-book-entry-substitutes-for-writing-of-letter-assignment" = true ∧
    has (letterTransferRules registerInstead) "1154-letter-assignment-by-entry-and-delivery" = true ∧
    openBy (letterTransferRules { registerInstead with delivery := none })
      "1154-letter-assignment-by-entry-and-delivery" = true ∧
    has (independentTransferRules { assignment with intent := .claimWithExpressExclusionOfMortgage })
      "1153-express-claim-transfer-without-mortgage-barred" = true ∧
    has (independentTransferRules { assignment with intent := .mortgageWithExpressExclusionOfClaim })
      "1153-express-mortgage-transfer-without-claim-barred" = true ∧
    (accessoryTransitionRule security .principal priorTransfer).supported = true ∧
    (accessoryTransitionRule security .arrears priorTransfer).supported = false := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
theorem actualDeliverySubstitutesAndPresumptionHaveOwnConditions :
    has (letterTransferRules { verified with delivery := some { delivery with method := .indirectPossession .yes .yes } })
      "1154-letter-assignment-by-written-form-and-delivery" = true ∧
    has (letterTransferRules presumedDelivery) "1154-letter-assignment-under-delivery-presumption" = true ∧
    eventFor (letterTransferRules presumedDelivery) "1154-letter-assignment-under-delivery-presumption" = none ∧
    refuted (letterTransferRules { presumedDelivery with presumption := some { viaPossession with rebuttedWithProof := .yes } })
      "1154-letter-assignment-under-delivery-presumption" = true ∧
    openBy (letterTransferRules { presumedDelivery with presumption := some { viaPossession with possession := happened 1 4 } })
      "1154-letter-assignment-under-delivery-presumption" = true ∧
    (certificationRule verified certificateRequest).supported = true ∧
    (certificationRule verified { certificateRequest with requestedBy := m.owner }).supported = false := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2300000 in
theorem bookAssignmentRequiresConcurrenceAndChecksLateRestriction :
    (bookTransferRule bookTransfer).supported = true ∧
    (bookTransferRule protectedBookTransfer).supported = true ∧
    (bookRestrictionRule protectedBookTransfer).supported = true ∧
    (bookTransferRule restrictedBeforeApplication).supported = false ∧
    (bookTransferRule { bookTransfer with transaction := { bookDeal with registration := ⟨none, .yes⟩ } }).supported = false ∧
    (bookTransferRule { bookTransfer with base := assignment }).supported = false := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem documentaryAlternativesAndContinuousChainSupportRegisterAppearance :
    has (certificateChainRules cleanChain) "1155-certificate-holder-has-as-if-register-position" = true ∧
    has (certificateChainRules cleanChain) "1155-court-assignment-order-is-equivalent" = true ∧
    has (certificateChainRules cleanChain) "1155-notarized-acknowledgment-is-equivalent" = true ∧
    refuted (certificateChainRules brokenChain) "1155-certificate-holder-has-as-if-register-position" = true ∧
    has (certificateChainRules brokenChain) "1155-notarized-acknowledgment-is-equivalent" = true ∧
    refuted (certificateChainRules lateLink) "1155-certificate-holder-has-as-if-register-position" = true ∧
    refuted (certificateChainRules acknowledgmentBeforeLegalTransfer) "1155-notarized-acknowledgment-is-equivalent" = true ∧
    refuted (certificateChainRules acknowledgmentBeforeLegalTransfer) "1155-certificate-holder-has-as-if-register-position" = true ∧
    has (certificateChainRules earlierAuthenticationOfAssignment) "1155-certificate-holder-has-as-if-register-position" = true ∧
    has (chainPresumptionRules cleanChain) "land-presumption-registered" = true ∧
    has (chainPresumptionRules cleanChain (some (contraryTitle, .yes))) "land-presumption-rebutted" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem registerRelianceKeepsBookAndPaperObstaclesAndCorrectionSeparate :
    has (chainRelianceRules cleanChain (.acquisition cleanChain.holder attemptedAcquisition) cleanPaper)
      "land-public-faith-acquisition" = true ∧
    refuted (chainRelianceRules cleanChain (.acquisition cleanChain.holder attemptedAcquisition)
      { cleanPaper with apparentRelevantInaccuracy := .yes }) "land-public-faith-acquisition" = true ∧
    refuted (chainRelianceRules cleanChain (.acquisition link2.toCreditor attemptedAcquisition) cleanPaper)
      "land-public-faith-acquisition" = true ∧
    refuted (chainRelianceRules cleanChain
      (.acquisition cleanChain.holder { attemptedAcquisition with reliance := { trust with objections := recorded recordedObjection } })
      cleanPaper) "land-public-faith-acquisition" = true ∧
    has (chainRelianceRules cleanChain (.performance partyPerformance) cleanPaper) "land-public-faith-performance" = true ∧
    has (chainRelianceRules cleanChain (.disposition thirdDisposition) cleanPaper) "land-public-faith-other-disposition" = true ∧
    has (chainAcquisitionRestrictionRules cleanChain cleanChain.holder visibleRestriction) "land-visible-or-known-restriction" = true ∧
    has (chainCorrectionRules cleanChain (.consent correction)) "land-correction-consent" = true ∧
    refuted (chainCorrectionRules cleanChain (.consent correctionForOtherEntryContent)) "land-correction-consent" = true ∧
    has (chainCorrectionRules cleanChain (.certificate correctionCertificate)) "land-certificate-presentation" = true ∧
    has (chainCorrectionRules cleanChain (.priorEntry correctionPrior)) "land-prior-entry-duty" = true ∧
    has (chainCorrectionRules cleanChain (.costs correctionCosts)) "land-correction-cost-requester" = true ∧
    has (chainCorrectionRules cleanChain (.limitation (.presentation correctionCertificate))) "land-correction-claim-unprescribable" = true ∧
    has (chainCorrectionRules cleanChain (.objection objectionInCorrection)) "land-correction-objection-entered" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem debtorProtectionAndOldCreditorNoticeRemainTimeAndRoleSpecific :
    (disapplicationOfDebtorProtectionRule newRelation).supported = true ∧
    (disapplicationOfDebtorProtectionRule { newRelation with legalRelation := .debtorAgainstPersonalClaim }).supported = false ∧
    (disapplicationOfDebtorProtectionRule { newRelation with regime := .securityMortgage }).supported = false ∧
    (disapplicationOfDebtorProtectionRule { newRelation with kind := .ongoingAccessory .yes }).supported = false ∧
    has (earlierCreditorNoticeRules newRelation protectedNotice) "1156-assignee-must-respect-owners-notice-to-former-creditor" = true ∧
    has (earlierCreditorNoticeRules newRelation noticeWithEarlyRegistration)
      "1156-registered-transfer-precludes-special-notice-protection" = true ∧
    has (earlierCreditorNoticeRules newRelation { protectedNotice with knowledge := { noKnowledge with knowsTransferAtReference := .yes } })
      "1156-knowledge-of-transfer-precludes-special-notice-protection" = true ∧
    openBy (earlierCreditorNoticeRules newRelation { protectedNotice with knowledge := { noKnowledge with examinedAt := day 6 10 } })
      "1156-assignee-must-respect-owners-notice-to-former-creditor" = true := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  { id := "HG-" ++ id, description, findings, asOf := m.asOf.tick? }

def package : Package where
  id := "mortgage-transfer-and-letter-reliance"
  title := "Teilhypotheken, Abtretung und Legitimation durch den Hypothekenbrief (§§ 1151–1156 BGB)"
  cases := [
    demo "1151-INTERNAL-RANK-CHANGE" "Die Forderung wurde in zwei zugeordnete Teile geteilt. Nur die beiden zugehörigen Teilhypotheken ändern ihren Rang untereinander. Die übrigen Voraussetzungen des Rangwechsels sind belegt."
      (rankRules division ranking),
    demo "1151-EXTERNAL-RANK-CHANGE" "Die Rangänderung umfasst eine andere Hypothek, die nach der vollständigen Teilungsakte zu keiner Teilforderung gehört."
      (rankRules division { ranking with advancingMortgage := "Fremde Hypothek N" }),
    demo "1151-SECOND-PART-UNRESOLVED" "Nur der erste Teil ist sicher zugeordnet. Die Akte zum zweiten im Rangvorgang genannten Teil ist ausdrücklich unvollständig."
      (rankRules { division with parts := division.parts.take 1, complete := .no } ranking),
    demo "1151-EVENT-BEFORE-DIVISION" "Der geplante Rangwechsel ist auf die beiden später genannten Teilhypotheken bezogen. Der behauptete Vollzug liegt aber bereits im Januar vor der Teilung im Februar."
      (rankRules division { ranking with relationChanged := happened 1 28 }),
    demo "1152-PARTIAL-CERTIFICATE-REPLACES-ORIGINAL-IN-SCOPE" "Nach wirksamer Teilung wurde ein eigener Hypothekenbrief für die Teilforderung F1 und die Teilhypothek M1 hergestellt. Der bisherige Brief war bis dahin einschlägig."
      (partialLetterRules division partialBrief),
    demo "1152-WRONG-CLAIM-AND-MORTGAGE-PAIR" "Der neue Teilbrief soll die erste Teilforderung erfassen, bezeichnet aber die zur zweiten Teilforderung gehörende Hypothek."
      (partialLetterRules division { partialBrief with mortgagePart := ranking.advancingMortgage }),
    demo "1152-AUTHORITY-BEFORE-ACTUAL-PRODUCTION" "Der Brief ist gesetzlich vorgesehen. Der maßgebliche Brieferstellungs- und Ersatzvorgang für den einzeln bezeichneten Teil ist noch nicht erfasst."
      (partialLetterRules { division with letter := .letter "" .unknown .unknown }
        { partialBrief with previousLetter := "", produced := .unknown }),
    demo "1152-BOOK-MORTGAGE" "Die Forderung wurde geteilt. Die Erteilung eines Hypothekenbriefes ist für diese Hypothek ausdrücklich ausgeschlossen."
      (partialLetterRules { division with letter := .book .yes } partialBrief),
    demo "1152-BRIEF-FORM-OPEN" "Die Teilung und der Teil sind belegt. Ob die Brieferteilung für diese Hypothek ausgeschlossen ist, steht noch nicht fest."
      (partialLetterRules { division with letter := .unknown } partialBrief),
    demo "1153-CLAIM-WITH-EXPRESS-EXCLUSION-OF-MORTGAGE" "Die Parteien sollen ausdrücklich die gewöhnliche besicherte Forderung ohne die dazugehörige Hypothek übertragen haben."
      (independentTransferRules { assignment with intent := .claimWithExpressExclusionOfMortgage }),
    demo "1153-MORTGAGE-WITH-EXPRESS-EXCLUSION-OF-CLAIM" "Die Parteien vereinbaren ausdrücklich nur die Übertragung der Hypothek und wollen die gesicherte Forderung ausnehmen."
      (independentTransferRules { assignment with intent := .mortgageWithExpressExclusionOfClaim }),
    demo "1153-PRINCIPAL-ALREADY-TRANSFERRED-BY-ANOTHER-LEGAL-GROUND" "Ein eigenständig geprüfter gesetzlicher Ablösungstatbestand trägt den persönlichen Forderungsübergang. Besondere dingliche Folgen für genau diese Hypothek sind gesondert beurteilt."
      [accessoryTransitionRule security .principal priorTransfer],
    demo "1153-ARREARS-OUTSIDE-SPECIAL-TRANSFER-RULE" "Die bezeichnete Rechtsposition umfasst allein rückständige Nebenleistungen. Der Forderungsübergang wurde nach gesondertem Maßstab rechtlich beurteilt."
      [accessoryTransitionRule security .arrears priorTransfer],
    demo "1154-WRITTEN-ASSIGNMENT-AND-PHYSICAL-DELIVERY" "Der bisherige Gläubiger erklärt am 12. März die Abtretung in gesetzlicher Schriftform und übergibt den zugeordneten Hypothekenbrief am 15. März."
      (letterTransferRules verified),
    demo "1154-REGISTER-ENTRY-IN-PLACE-OF-WRITING" "Der Gläubiger übergibt den Brief am 15. März. Die Abtretung wird am 1. April wirksam eingetragen, ein selbständiger Schriftformbeleg fehlt."
      (letterTransferRules registerInstead),
    demo "1154-ENTRY-ALONE-DOES-NOT-VERIFY-DELIVERY" "Der Eintrag bestätigt die konkret zugeordnete Abtretung. Wie der neue Gläubiger den Brief erlangt hat, ist offen."
      (letterTransferRules { registerInstead with delivery := none }),
    demo "1154-ASSIGNEE-ALREADY-HAS-POSSESSION" "Bei der wirksamen Einigung besaß die Abtretungsempfängerin gerade diesen Hypothekenbrief. Diese Besitzlage und ihr rechtlicher Bezug zur Einigung sind belegt."
      (letterTransferRules { verified with
        delivery := some { delivery with event := assignment.agreement, method := .alreadyPossessed .yes } }),
    demo "1154-CONSTITUTUM-POSSESSORIUM" "Der bisherige Gläubiger besitzt den Brief und gibt der neuen Gläubigerin daran wirksam mittelbaren Besitz."
      (letterTransferRules { verified with delivery := some { delivery with method := .indirectPossession .yes .yes } }),
    demo "1154-ASSIGNMENT-OF-RETURN-RIGHT" "Ein Dritter besitzt genau den Hypothekenbrief. Der bisherige Gläubiger tritt den dazugehörigen Herausgabeanspruch wirksam an die neue Gläubigerin ab."
      (letterTransferRules { verified with
        delivery := some { delivery with method := .assignedRightToReturn "Dritter Dirk" .yes .yes } }),
    demo "1154-ACCESS-AGREED-AT-REGISTRY" "Die neue Gläubigerin erhält aufgrund der vereinbarten Abrede das rechtlich bestätigte Recht, sich den konkreten Brief beim zuständigen Grundbuchamt aushändigen zu lassen."
      (letterTransferRules { verified with
        delivery := some { delivery with method := .agreedAccessAtRegister assignment.registry .yes } }),
    demo "1154-PHYSICAL-HANDOVER-BY-WRONG-PERSON" "Der bezeichnete Briefvorgang stammt vom Grundstückseigentümer. Eine zugeordnete Übergabe des bisherigen Gläubigers ist nicht Teil dieses Belegs."
      (letterTransferRules { verified with delivery := some { delivery with giver := m.owner } }),
    demo "1154-WRITING-MISSING-AND-NO-REPLACEMENT-ENTRY" "Übergabe ist belegt. Schriftform und ein die Schriftform ersetzender Grundbucheintrag werden für den konkret bezeichneten Vorgang ausdrücklich verneint."
      (letterTransferRules { verified with
        writing := some { written with atTime := .absent, issuedInStatutoryWriting := .no }
        entered := some { entered with atTime := .absent, enteredThisAssignmentValidly := .no } }),
    demo "1154-POSSESSION-SUPPORTS-REBUTTABLE-DELIVERY" "Schriftform und nachgewiesener Besitz des richtigen Hypothekenbriefs sind belegt. Die Akte enthält nach Prüfung keinen Gegenbeweis gegen die Übergabevermutung."
      (letterTransferRules presumedDelivery),
    demo "1154-DELIVERY-PRESUMPTION-REBUTTED" "Briefbesitz ist belegt. Ein gesonderter durchgreifender Gegenbeweis widerlegt jedoch die daraus folgende Übergabevermutung."
      (letterTransferRules { presumedDelivery with presumption := some { viaPossession with rebuttedWithProof := .yes } }),
    demo "1154-POSSESSION-BEFORE-ISSUE-IS-DISPUTED" "Der behauptete Besitz des bereits ausgestellten Briefs soll vor der nachgewiesenen Brieferteilung liegen."
      (letterTransferRules { presumedDelivery with presumption := some { viaPossession with possession := happened 1 4 } }),
    demo "1154-NEW-CREDITOR-REQUESTS-AUTHENTICATION" "Die neue Gläubigerin verlangt vom bisherigen Gläubiger die öffentliche Beglaubigung ihrer konkret bezeichneten Abtretungserklärung."
      [certificationRule verified certificateRequest],
    demo "1154-OWNER-REQUESTS-AUTHENTICATION" "Die Grundstückseigentümerin stellt das Beglaubigungsverlangen. Die neue Gläubigerin hat es im geprüften Vorgang nicht erhoben."
      [certificationRule verified { certificateRequest with requestedBy := m.owner }],
    demo "1154-BOOK-MORTGAGE-AGREEMENT-AND-ENTRY" "Die Erteilung des Hypothekenbriefs ist ausgeschlossen. Wirksame Einigung und Eintragung für dieselbe Abtretung sind belegt."
      [bookTransferRule bookTransfer],
    demo "1154-BOOK-MORTGAGE-AGREEMENT-WITHOUT-ENTRY" "Eine Einigung über die Buchhypothek liegt vor. Die notwendige Eintragung ist nachweislich noch nicht erfolgt."
      [bookTransferRule { bookTransfer with transaction := { bookDeal with registration := ⟨none, .yes⟩ } }],
    demo "1154-BOOK-ROUTE-DOES-NOT-ESTABLISH-LETTER-TRANSFER" "Die übrige Grundbuchakte ist vorhanden. Tatsächlich betrifft der Vorgang nach Fallprämisse die konkrete Briefhypothek."
      [bookTransferRule { bookTransfer with base := assignment }],
    demo "1154-878-LATER-LIMITATION-PROTECTION" "Gerade die Einigung über die Abtretung der Buchhypothek war bereits bindend und der richtige Eintragungsantrag bereits gestellt, bevor eine Verfügungsbeschränkung eintrat."
      [bookTransferRule protectedBookTransfer, bookRestrictionRule protectedBookTransfer],
    demo "1154-878-APPLICATION-AFTER-LIMITATION" "Der Eintragungsantrag für die Buchhypothek wird erst nach der maßgeblichen Verfügungsbeschränkung gestellt."
      [bookTransferRule restrictedBeforeApplication, bookRestrictionRule restrictedBeforeApplication],
    demo "1155-CONTINUOUS-CHAIN-THREE-KINDS" "Dora besitzt den richtigen Brief. Eine beglaubigte Abtretung, ein gerichtlicher Überweisungsbeschluss und ein beglaubigtes Anerkenntnis eines gesetzlichen Übergangs ergeben eine einheitliche Reihe vom Buchgläubiger bis zu Dora."
      (certificateChainRules cleanChain),
    demo "1155-BROKEN-CHAIN-VALID-STEP-REMAINS" "Die beglaubigte Erklärung und das Anerkenntnis sind dem richtigen Brief zugeordnet. Eine an den ersten Empfänger anschließende dokumentierte Übertragung fehlt."
      (certificateChainRules brokenChain),
    demo "1155-FOREIGN-PAPER-IN-CHAIN" "Der gerichtliche Beschluss ist einer anderen Briefurkunde zugeordnet, während die übrigen Glieder den hier geprüften Brief betreffen."
      (certificateChainRules { cleanChain with items := [link1, { link2 with paper := "Fremder Brief Z" }, link3] }),
    demo "1155-NOTARIZED-LINK-ISSUED-TOO-LATE" "Die letzte maßgebliche Urkunde wird erst nach dem hier betrachteten Vertrauensvorgang ausgestellt."
      (certificateChainRules lateLink),
    demo "1155-ANTICIPATORY-STATUTORY-ACKNOWLEDGMENT" "Das Anerkenntnis wird am 9. April erklärt, obwohl der bezeichnete gesetzliche Übergang erst am 10. April stattfinden soll. Die öffentliche Beglaubigung am 14. April ändert diese Reihenfolge nicht."
      (certificateChainRules acknowledgmentBeforeLegalTransfer),
    demo "1155-CERTIFIED-DECLARATION-BEFORE-ASSIGNMENT-TAKES-EFFECT" "Die gewöhnliche Abtretungserklärung wird am 30. März öffentlich beglaubigt. Der darin bezeichnete rechtsgeschäftliche Abtretungsvorgang wird erst am 1. April abgeschlossen."
      (certificateChainRules earlierAuthenticationOfAssignment),
    demo "1155-POSSESSION-IS-OPEN" "Form und inhaltlicher Zusammenhang der Kette sind belegt. Ob Dora bei dem Vorgang den einschlägigen Originalbrief besitzt, bleibt offen."
      (certificateChainRules { cleanChain with possessesGenuineRelevantLetter := .unknown }),
    demo "1155-891-PRESUMPTION-AND-INDEPENDENT-COUNTERPROOF" "Die Urkundenkette ist geschlossen. Eine andere Person erbringt für die identische Rechtsposition einen eigenständigen materiellen Gegenbeweis gegen die Vermutung."
      (chainPresumptionRules cleanChain (some (contraryTitle, .yes))),
    demo "1155-892-GOOD-FAITH-ACQUISITION" "Der gutgläubige Erwerber Timo handelt mit der durch die Urkundenkette ausgewiesenen Besitzerin. Einschlägige Kenntnis und Widerspruch sind bei Vollendung verneint."
      (chainRelianceRules cleanChain (.acquisition cleanChain.holder attemptedAcquisition) cleanPaper),
    demo "1155-892-POSITIVE-KNOWLEDGE" "Timo kennt im maßgeblichen Zeitpunkt die konkrete Unrichtigkeit der Hypothekenposition."
      (chainRelianceRules cleanChain (.acquisition cleanChain.holder
        { attemptedAcquisition with reliance := { trust with knowledge := [⟨gSubject, "Timo", .inaccuracy, snapshot.stateAt, .yes⟩] } }) cleanPaper),
    demo "1155-892-REGISTERED-OBJECTION" "Bei Vollendung ist ein wirksamer Widerspruch gegen dieselbe Grundbuchposition eingetragen."
      (chainRelianceRules cleanChain (.acquisition cleanChain.holder
        { attemptedAcquisition with reliance := { trust with objections := recorded recordedObjection } }) cleanPaper),
    demo "1155-1140-BRIEF-DISCLOSES-INACCURACY" "Die Kette bleibt geschlossen. Der einschlägige Hypothekenbrief lässt aber bei der bezeichneten Verfügung die konkrete Unrichtigkeit erkennen."
      (chainRelianceRules cleanChain (.acquisition cleanChain.holder attemptedAcquisition)
        { cleanPaper with apparentRelevantInaccuracy := .yes }),
    demo "1155-892-PROTECTED-ACCESSORY-DEFENSE" "Bei der zugeordneten laufenden Nebenleistung ist eine geschützte Eigentümereinwendung nach § 1158 gegeben, gegen die der Gläubiger öffentlichen Glauben geltend machen möchte."
      (chainRelianceRules { cleanChain with kind := .ongoingAccessory .yes } (.acquisition cleanChain.holder attemptedAcquisition)
        { cleanPaper with relianceAgainst1158OwnerDefense := .yes }),
    demo "1155-893-PAYMENT-TO-LEGITIMATED-HOLDER" "Timo leistet aufgrund des in der Kette ausgewiesenen Hypothekenrechts an die Briefbesitzerin. Die dafür maßgeblichen Gutglaubensvoraussetzungen sind belegt."
      (chainRelianceRules cleanChain (.performance partyPerformance) cleanPaper),
    demo "1155-893-OTHER-DISPOSITION" "Timo und die Briefbesitzerin treffen ein konkret bezogenes Verfügungsgeschäft außerhalb des Erwerbstatbestands des § 892. Die übrigen Voraussetzungen des § 893 sind belegt."
      (chainRelianceRules cleanChain (.disposition thirdDisposition) cleanPaper),
    demo "1155-892-RESTRICTION-IS-VISIBLE" "Bei der durch die Briefkette getragenen Rechtsverfolgung ist eine für gerade diese Hypothek wirkende Verfügungsbeschränkung für den Erwerb ersichtlich."
      (chainAcquisitionRestrictionRules cleanChain cleanChain.holder visibleRestriction),
    demo "1155-894-896-ANALOGOUS-CORRECTION-AND-PRESENTATION" "Der eigenständige Gegenbeweis benennt Evas materielle Rechtsposition. Für die bezeichnete Berichtigung muss die Briefbesitzerin auch den tatsächlich erforderlichen Brief vorlegen."
      (chainCorrectionRules cleanChain (.consent correction) ++ chainCorrectionRules cleanChain (.certificate correctionCertificate)),
    demo "1155-894-DIFFERENT-ENTRY-CONTENT" "Grundstück, Hypothek und Name des Buchgläubigers stimmen überein. Das Berichtigungsdossier setzt jedoch einen anderen Eintragungsinhalt voraus als den für die Kette belegten Buchstand."
      (chainCorrectionRules cleanChain (.consent correctionForOtherEntryContent)),
    demo "1155-895-897-898-NECESSARY-PRIOR-ENTRY-COSTS-AND-LIMITATION" "Für die Berichtigung ist eine Voreintragung erforderlich. Kosten der notwendigen Erklärung und Unverjährbarkeit des Vorlegungsanspruchs werden gesondert beurteilt."
      (chainCorrectionRules cleanChain (.priorEntry correctionPrior) ++ chainCorrectionRules cleanChain (.costs correctionCosts) ++
        chainCorrectionRules cleanChain (.limitation (.presentation correctionCertificate))),
    demo "1155-899-OBJECTION-BY-ORDER" "Eine einschlägige einstweilige Verfügung trägt die tatsächliche Eintragung eines Widerspruchs für den eigenständig belegten Berichtigungsfall."
      (chainCorrectionRules cleanChain (.objection objectionInCorrection)),
    demo "1156-DINGLICHE-RELATION-ORDINARY-MORTGAGE" "Die gewöhnliche Hypothek mitsamt der Hauptforderung ist auf Nora übergegangen. Geprüft wird Olgas Rechtsverhältnis als Grundstückseigentümerin."
      [disapplicationOfDebtorProtectionRule newRelation],
    demo "1156-PERSONAL-CLAIM-RELATION-IS-SEPARATE" "Die Fallfrage betrifft den Eigentümer in einer eigenständigen Rolle als persönlicher Schuldner der übertragenen Forderung."
      [disapplicationOfDebtorProtectionRule { newRelation with legalRelation := .debtorAgainstPersonalClaim }],
    demo "1156-SECURITY-MORTGAGE-EXCLUDED" "Die konkret übertragene Hypothek ist als Sicherungshypothek belegt."
      [disapplicationOfDebtorProtectionRule { newRelation with regime := .securityMortgage }],
    demo "1156-SPECIAL-1158-ACCESSORY" "Eine künftig fällige Nebenleistung gehört nach ausdrücklicher Beurteilung zu dem in § 1158 geregelten privilegierten Ausschnitt."
      [disapplicationOfDebtorProtectionRule { newRelation with kind := .ongoingAccessory .yes }],
    demo "1156-OLD-CREDITOR-NOTICE-EXACT-ABSENCE" "Olga kündigt nach der Abtretung wirksam gegenüber Gabriel als früherem Gläubiger. Bei Zugang kennt sie die Abtretung nachweislich nicht, und diese wird erst zehn Tage später eingetragen."
      (earlierCreditorNoticeRules newRelation protectedNotice),
    demo "1156-OLD-CREDITOR-NOTICE-ACTUAL-KNOWLEDGE" "Olga kennt im konkreten Kündigungszeitpunkt den Übergang auf Nora. Die Kündigung richtet sich gleichwohl an den früheren Gläubiger."
      (earlierCreditorNoticeRules newRelation
        { protectedNotice with knowledge := { noKnowledge with knowsTransferAtReference := .yes } }),
    demo "1156-OLD-CREDITOR-NOTICE-REGISTERED-TRANSFER" "Die Übertragung auf Nora ist beim Zugang der an den früheren Gläubiger gerichteten Kündigung tatsächlich bereits eingetragen."
      (earlierCreditorNoticeRules newRelation noticeWithEarlyRegistration),
    demo "1156-NOTICE-AND-ENTRY-INCONSISTENT" "Behauptete bestehende Eintragung und gesondert nachgewiesene erstmalige Eintragung erst nach Zugang beziehen sich auf dieselbe Übertragung."
      (earlierCreditorNoticeRules newRelation
        { protectedNotice with registered := { noEntry with entryExistsAtReference := .yes } }),
    demo "1156-HISTORICAL-KNOWLEDGE-OPEN" "Eine spätere Kenntnisprüfung am 10. Juni ist belegt. Für den maßgeblichen Kündigungszeitpunkt des 5. Juni fehlt der Kenntnisbefund."
      (earlierCreditorNoticeRules newRelation
        { protectedNotice with knowledge := { noKnowledge with examinedAt := day 6 10, knowsTransferAtReference := .yes } }),
    demo "1156-NOTICE-PREDATES-TRANSFER" "Die identische Kündigung ging schon vor dem nachgewiesenen Übergang der Forderung und Hypothek zu."
      (earlierCreditorNoticeRules newRelation
        { protectedNotice with notice := { toOldCreditor with received := happened 3 25 } })]

end GermanLegalLean.BGB.MortgageTransferAndLetterReliance
