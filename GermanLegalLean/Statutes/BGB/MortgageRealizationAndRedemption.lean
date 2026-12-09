import GermanLegalLean.Statutes.BGB.MortgageOwnerSatisfaction

namespace GermanLegalLean.BGB.MortgageRealizationAndRedemption

open AvoidanceGrounds (Moment Observation)
open MortgageEstablishmentAndScope (ActiveSecurity MortgageRef Money EncumberedChattel chattelScopeRules)
open MortgageOwnerSatisfaction (OwnerCase MortgageMaturity SettlementMethod WantedDocument PaidComponent
  PresentationPurpose SettlementQuarterAnchor afterFollowingQuarter)

abbrev enforcementSource := "bgb.1147.1.realization-through-enforcement"
abbrev registeredOwnerSource := "bgb.1148.1.registered-owner-assumed-in-creditors-favour"
abbrev actualOwnerSource := "bgb.1148.2.unregistered-owners-objections-unaffected"
abbrev noPreDueTransferSource := "bgb.1149.1.no-pre-due-power-to-demand-title"
abbrev noPreDuePrivateSaleSource := "bgb.1149.1.no-pre-due-power-for-private-sale"
abbrev mortgageRedemptionSource := "bgb.1150.1.analogous-redemption-against-demand-on-land"
abbrev mortgageLetterSource := "bgb.1150.1.analogous-exchange-of-documents"
abbrev mortgageEndorsementSource := "bgb.1150.1.analogous-partial-payment-documents"
abbrev rightAtRiskSource := "bgb.268.1.1.person-at-risk-of-losing-a-right"
abbrev possessionAtRiskSource := "bgb.268.1.2.possessor-at-risk-of-loss"
abbrev depositSource := "bgb.268.2.1.redemption-by-deposit"
abbrev setoffSource := "bgb.268.2.1.redemption-by-setoff"
abbrev transitionSource := "bgb.268.3.1.proportionate-statutory-transfer"
abbrev prioritySource := "bgb.268.3.2.no-transfer-prejudice-to-creditor"

private def premise (label : String) (value : Evidence) (refs : List String) : Guard :=
  .fact label value refs

private def gap (label : String) (refs : List String) : Guard := premise label .unknown refs

private def branch (id : String) (refs : List String) (subject outcome : String) (guard : Guard)
    (event : Observation := .unknown) : Branch String :=
  ⟨id, refs, subject, outcome, guard, event.when?.bind Moment.tick?⟩

private def sameMoment (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a

private def order (earlier later : Observation) (refs : List String) : Guard :=
  let label := "Der zugeordnete erste Vorgang liegt spätestens beim zweiten vor"
  match earlier, later with
  | .occurred a, .occurred b => .check label (a.noLaterThan b)
  | .disputed, _ | _, .disputed => premise label .disputed refs
  | .absent, _ | _, .absent => premise label .no refs
  | _, _ => gap label refs

structure Pursuit where
  id : String
  mortgage : String
  land : String
  claim : String
  claimant : String
  targetedPerson : String
  act : Observation := .unknown
  inRemUnderThisMortgage : Evidence := .unknown
  holderOfThisSecurityAtAct : Evidence := .unknown
  deriving Repr

def Pursuit.guard (p : Pursuit) (s : ActiveSecurity) : Guard :=
  let m := s.mortgage
  let refs := [enforcementSource]
  .all [s.guard,
    .check "Rechtsverfolgung geht vom zugeordneten Gläubiger aus und betrifft genau Hypothek, Grundstück und Forderung"
      (!p.id.isEmpty && p.mortgage == m.id && p.land == m.land.id && p.claim == m.securedClaim && p.claimant == m.creditor),
    p.act.seen m.asOf "Handlung zur Geltendmachung des konkret bezeichneten Rechts aus der Hypothek" refs,
    order s.began p.act refs,
    premise "Die Rechtsverfolgung richtet sich auf diese dingliche Position" p.inRemUnderThisMortgage refs,
    premise "Die Person ist beim festgestellten Vorgang Gläubiger der konkreten Hypothek"
      p.holderOfThisSecurityAtAct refs]

inductive RealizationObject where
  | parcel (id : String)
  | chattel (item : EncumberedChattel) (coverageContinuesAtAct : Evidence)
  | otherSecuredAsset (id : String) (legallyInCollateralAtAct : Evidence)
  | unknown | disputed
  deriving Repr

def RealizationObject.id? : RealizationObject → Option String
  | .parcel id | .otherSecuredAsset id _ => some id
  | .chattel a _ => some a.item.id
  | _ => none

def RealizationObject.coverage (a : RealizationObject) (s : ActiveSecurity) (atAct : Observation) : Guard :=
  let refs := [enforcementSource]
  match a with
  | .parcel id => .check "Zwangsvollstreckungsobjekt ist das belastete Grundstück" (id == s.mortgage.land.id)
  | .chattel asset continues => .all [
      .any ((chattelScopeRules s asset).map (·.guard)),
      order asset.attachedSince atAct refs,
      premise "Genau diese Sache haftet bei der konkreten Verwertung aus der Hypothek fort" continues refs]
  | .otherSecuredAsset id assessed => .all [
      .check "Sonstiger Haftungsgegenstand ist vom unmittelbaren Grundstück unterscheidbar"
        (!id.isEmpty && id != s.mortgage.land.id),
      premise "Haftungsumfang im maßgeblichen Zeitpunkt umfasst gerade diesen anderen Gegenstand" assessed refs]
  | .unknown => gap "Das beabsichtigte Verwertungsobjekt ist noch zuzuordnen" refs
  | .disputed => premise "Verwertungsobjekt oder Zuordnung zum Haftungsverband ist streitig" .disputed refs

inductive RealizationMode where
  | enforcement (procedure : String) (measureLegallyConfirmedByProceduralLaw : Evidence)
  | outsideEnforcement | unknown | disputed
  deriving Repr

def realizationRules (s : ActiveSecurity) (p : Pursuit) (target : RealizationObject) (mode : RealizationMode) : List (Branch String) :=
  let refs := [enforcementSource]
  let scope := Guard.all [p.guard s, target.coverage s p.act]
  let procedure := match mode with
    | .enforcement id checked => Guard.all [
        .check "Gesetzlicher Vollstreckungsvorgang ist konkret bezeichnet" !id.isEmpty,
        premise "Fälligkeit oder anderer Rechtsgrund der Verwertung, Verfahrensvoraussetzungen und tatsächlicher Vollstreckungsschritt sind gesondert beurteilt"
          checked refs]
    | .outsideEnforcement => .bottom
    | .unknown => gap "Ob die Handlung ein konkret zulässiger vollstreckungsrechtlicher Schritt ist" refs
    | .disputed => premise "Rechtsgrund und vollstreckungsrechtliche Einordnung der konkreten Handlung sind streitig" .disputed refs
  let subject := target.id?.getD p.id
  [branch "1147-satisfaction-from-this-object-is-through-enforcement" refs subject
      "Der gesetzliche Weg der Befriedigung aus diesem Haftungsgegenstand ist die Zwangsvollstreckung."
      scope p.act,
   branch "1147-actual-measure-follows-enforcement-route" refs subject
      "Die konkret belegte Maßnahme verwirklicht den gesetzlichen Vollstreckungsweg bezüglich dieses Haftungsgegenstands."
      (.all [scope, procedure]) p.act]

structure RegisteredParty where
  land : String
  person : String
  registeredAtPursuit : Evidence := .unknown
  creditorFavour : Evidence := .unknown
  deriving Repr

def registeredPartyRule (s : ActiveSecurity) (p : Pursuit) (r : RegisteredParty) : Branch String :=
  let refs := [registeredOwnerSource]
  branch "1148-registered-person-is-treated-as-owner-for-creditors-pursuit" refs r.person
    "Für diese Verfolgung der Hypothek gilt die eingetragene Person zugunsten des Gläubigers als Eigentümer."
    (.all [p.guard s, .check "Grundbucheintrag und Adressat betreffen dieselbe Person und dasselbe Grundstück"
        (!r.person.isEmpty && p.targetedPerson == r.person && r.land == p.land),
      premise "Diese Person war bei genau dieser Rechtsverfolgung als Eigentümer eingetragen" r.registeredAtPursuit refs,
      premise "Geltendmachung der Eigentümerfiktion wirkt im geprüften Ausschnitt zugunsten des Gläubigers"
        r.creditorFavour refs]) p.act

structure OwnerObjection where
  id : String
  owner : String
  mortgage : String
  land : String
  claim : String
  actualOwnerAtPursuit : Evidence := .unknown
  notRegisteredAtPursuit : Evidence := .unknown
  objectionBelongsToOwnerAgainstThisMortgage : Evidence := .unknown
  deriving Repr

def ownerObjectionRule (s : ActiveSecurity) (p : Pursuit) (d : OwnerObjection) : Branch String :=
  let refs := [actualOwnerSource]
  branch "1148-unregistered-actual-owner-can-assert-own-objection" refs d.id
    "Die Berechtigung des nicht eingetragenen Eigentümers, diese Einwendung gegen die Hypothek geltend zu machen, bleibt erhalten."
    (.all [p.guard s,
      .check "Einwendung ist personell bezeichnet und genau dieser Hypothek, Fläche und Forderung zugeordnet"
        (!d.id.isEmpty && !d.owner.isEmpty && d.mortgage == p.mortgage && d.land == p.land && d.claim == p.claim),
      premise "Die einwendungsberechtigte Person ist bei der konkreten Rechtsverfolgung tatsächlich Eigentümer"
        d.actualOwnerAtPursuit refs,
      premise "Die tatsächliche Eigentümerperson ist zum maßgeblichen Zeitpunkt nicht als Eigentümer eingetragen"
        d.notRegisteredAtPursuit refs,
      premise "Gerade diese Einwendung steht der bezeichneten Person materiell gegenüber dieser Hypothek zu"
        d.objectionBelongsToOwnerAgainstThisMortgage refs]) p.act

inductive GrantPurpose where
  | demandTitleTransfer
  | realizeByPrivateSale
  | both | different | unknown | disputed
  deriving Repr

structure PowerGrant where
  id : String
  mortgage : String
  land : String
  claim : String
  grantor : String
  creditor : String
  agreed : Observation := .unknown
  actualOwnerAtGrant : Evidence := .unknown
  creditorAtGrant : Evidence := .unknown
  purpose : GrantPurpose := .unknown
  seeksSatisfactionFromLand : Evidence := .unknown
  completeMaturityAssessment : Evidence := .unknown
  deriving Repr

def preDueGrantRules (s : OwnerCase) (g : PowerGrant) (maturity : MortgageMaturity) : List (Branch String) :=
  let m := s.mortgage
  let refs := [noPreDueTransferSource, noPreDuePrivateSaleSource]
  let atGrant := { s with mortgage := { m with owner := g.grantor, creditor := g.creditor } }
  let beforeDue := match g.agreed.when? with
    | some t =>
      .all [premise "Die dingliche Fälligkeit im Verhältnis zum damaligen Eigentümer ist vollständig geprüft"
          (match g.completeMaturityAssessment with | .no => .unknown | other => other) refs,
        .deny (maturity.byTime atGrant t)]
    | none => gap "Zeitpunkt der Rechtseinräumung für den Fälligkeitsvergleich" refs
  let basis := Guard.all [s.guard,
    .check "Rechtseinräumung betrifft Hypothek, Grundstück, Forderung und zwei bezeichnete Beteiligte"
      (!g.id.isEmpty && !g.grantor.isEmpty && !g.creditor.isEmpty && g.mortgage == m.id && g.land == m.land.id &&
        g.claim == m.securedClaim),
    g.agreed.seen m.asOf "Zeitpunkt der Vereinbarung über die Befriedigung aus dem Grundstück" refs,
    premise "Der Einräumende war bei der Rechtseinräumung tatsächlich Eigentümer" g.actualOwnerAtGrant refs,
    premise "Der Empfänger war bei der Rechtseinräumung Gläubiger der Hypothek" g.creditorAtGrant refs,
    premise "Die bezeichnete Vereinbarung räumt gerade zum Zwecke der Gläubigerbefriedigung ein Recht ein"
      g.seeksSatisfactionFromLand refs, beforeDue]
  let power (check : GrantPurpose → Bool) : Guard := match g.purpose with
    | .unknown => gap "Bedeutung und Umfang des eingeräumten Rechts sind offen" refs
    | .disputed => premise "Bedeutung und Umfang des eingeräumten Rechts sind streitig" .disputed refs
    | stated => .check "Die Vereinbarung enthält die bezeichnete Befriedigungsbefugnis" (check stated)
  [branch "1149-cannot-grant-pre-due-right-to-demand-title" [noPreDueTransferSource] g.id
      "Vor Eintritt der Fälligkeit gegenüber dem Eigentümer kann der Gläubiger dieses Recht, die Eigentumsübertragung zur Befriedigung zu verlangen, nicht eingeräumt erhalten."
      (.all [basis, power fun | .demandTitleTransfer | .both => true | _ => false]) g.agreed,
   branch "1149-cannot-grant-pre-due-right-to-realize-by-private-sale" [noPreDuePrivateSaleSource] g.id
      "Vor Eintritt der Fälligkeit gegenüber dem Eigentümer kann der Gläubiger dieses Recht zur Veräußerung außerhalb der Zwangsvollstreckung nicht eingeräumt erhalten."
      (.all [basis, power fun | .realizeByPrivateSale | .both => true | _ => false]) g.agreed]

inductive ExecutionObject where
  | thing (item : Possession.Thing)
  | anotherAsset (id : String) (legallyExecutionObject : Evidence)
  deriving Repr

def ExecutionObject.id : ExecutionObject → String
  | .thing item => item.id
  | .anotherAsset id _ => id

private def ExecutionObject.identified (o : ExecutionObject) (refs : List String) : Guard :=
  match o with
  | .thing item => item.identified
  | .anotherAsset id suitable => .all [.check "Anderer Vollstreckungsgegenstand ist bezeichnet" !id.isEmpty,
      premise "Dieser Gegenstand ist als sonstiger Vollstreckungsgegenstand rechtlich eingeordnet" suitable refs]

private def ExecutionObject.isPhysicalThing : ExecutionObject → Guard
  | .thing t => .any [t.isKind .land possessionAtRiskSource, t.isKind .movable possessionAtRiskSource]
  | .anotherAsset .. => .bottom

structure RedemptionClaim where
  id : String
  creditor : String
  debtor : String
  asOf : Moment
  outstandingImmediatelyBeforePayment : Money
  personalClaimAgainstThisDebtorExists : Evidence := .unknown
  outstandingAtRelevantTimeEstablished : Evidence := .unknown
  normApplicable : Evidence := .unknown
  deriving Repr

private def RedemptionClaim.guarded (c : RedemptionClaim) : Guard := .all [
  .check "Gläubiger und genau bezeichnete zu befriedigende Forderung sind bestimmt"
    (!c.id.isEmpty && !c.creditor.isEmpty),
  premise "Normenstand und zeitliche Anwendbarkeit für den Ablösungsfall sind belegt"
    c.normApplicable [rightAtRiskSource, mortgageRedemptionSource]]

structure DirectExecution where
  id : String
  claim : String
  creditor : String
  debtor : String
  target : ExecutionObject
  started : Observation := .unknown
  lawfulOwnershipAtRelevantTime : Evidence := .unknown
  genuinelyPursuedAtRelevantTime : Evidence := .unknown
  deriving Repr

structure LandSatisfactionDemand where
  pursuit : Pursuit
  targetParcel : String
  demandsSatisfactionFromThisLand : Evidence := .unknown
  operativeAtRelevantTime : Evidence := .unknown
  deriving Repr

inductive RedemptionTrigger where
  | ordinaryExecution (d : DirectExecution)
  | mortgageDemand (s : ActiveSecurity) (d : LandSatisfactionDemand)
  deriving Repr

def RedemptionTrigger.id : RedemptionTrigger → String
  | .ordinaryExecution d => d.id
  | .mortgageDemand _ d => d.pursuit.id

def RedemptionTrigger.target : RedemptionTrigger → ExecutionObject
  | .ordinaryExecution d => d.target
  | .mortgageDemand s _ => .thing s.mortgage.land

def RedemptionTrigger.refs (t : RedemptionTrigger) (base : List String) : List String :=
  match t with | .ordinaryExecution _ => base | .mortgageDemand .. => mortgageRedemptionSource :: base

def RedemptionTrigger.guard (t : RedemptionTrigger) (c : RedemptionClaim) (reviewAt : Moment) : Guard :=
  let refs := t.refs [rightAtRiskSource, possessionAtRiskSource]
  let trigger := match t with
    | .ordinaryExecution d => Guard.all [
        .check "Betreibender Gläubiger, Schuldner, Forderung und Vollstreckungsverfahren sind identisch"
          (!d.id.isEmpty && !c.debtor.isEmpty && d.creditor == c.creditor && d.debtor == c.debtor && d.claim == c.id),
        d.started.seen reviewAt "Betreiben der konkreten Zwangsvollstreckung hat bereits begonnen" refs,
        premise "Vollstreckungsgegenstand gehört im maßgeblichen Zeitpunkt dem Vollstreckungsschuldner"
          d.lawfulOwnershipAtRelevantTime refs,
        premise "Der Gläubiger betreibt diese Zwangsvollstreckung bei der geprüften Drittgefährdung tatsächlich"
          d.genuinelyPursuedAtRelevantTime refs]
    | .mortgageDemand s d => Guard.all [
        d.pursuit.guard s,
        .check "Privilegierter Verwertungsanlass und Forderung betreffen dasselbe Grundstück und denselben Gläubiger"
          (c.id == d.pursuit.claim && c.creditor == d.pursuit.claimant && d.targetParcel == s.mortgage.land.id &&
           sameMoment c.asOf s.mortgage.asOf),
        d.pursuit.act.seen reviewAt "Verlangen nach Befriedigung aus gerade diesem Grundstück wurde bereits erhoben" refs,
        premise "Das Verlangen ist konkret auf Befriedigung aus dem belasteten Grundstück gerichtet"
          d.demandsSatisfactionFromThisLand refs,
        premise "Das Verlangen aus dem Grundstück ist bei der geprüften Drittgefährdung als Verwertungsanlass weiterhin einschlägig"
          d.operativeAtRelevantTime refs]
  .all [c.guarded, .check "Prüfzeitpunkt liegt spätestens bei der Bewertung" (reviewAt.noLaterThan c.asOf),
    t.target.identified refs, trigger]

inductive ThreatenedPosition where
  | right (id : String) (heldAndLegallyConcernsExactObject : Evidence) (lossThroughExecution : Evidence)
  | possession (actualPossessorOfThing : Evidence) (lossThroughExecution : Evidence)
  | unknown | disputed
  deriving Repr

structure ThirdParty where
  person : String
  triggerId : String
  objectId : String
  reviewAt : Moment
  thirdRelativeToProceeding : Evidence := .unknown
  position : ThreatenedPosition := .unknown
  deriving Repr

def ThirdParty.bases (p : ThirdParty) (c : RedemptionClaim) (t : RedemptionTrigger) : Guard × Guard :=
  let refs := t.refs [rightAtRiskSource, possessionAtRiskSource]
  let base := Guard.all [t.guard c p.reviewAt,
    .check "Beleg betrifft eine bestimmte dritte Person, den exakt zugeordneten Auslöser und genau diesen Vollstreckungsgegenstand"
      (!p.person.isEmpty && p.person != c.creditor && p.triggerId == t.id && p.objectId == t.target.id),
    match t with
    | .ordinaryExecution d => .check "Der Dritte ist vom Schuldner der betriebenen Vollstreckung verschieden" (p.person != d.debtor)
    | .mortgageDemand .. => .top,
    premise "Leistender ist für diese Ablösung Dritter im Verhältnis zu den unmittelbar Beteiligten des konkreten Vorgangs"
      p.thirdRelativeToProceeding refs]
  let (right, possession) := match p.position with
    | .right id held danger => (Guard.all [.check "Gefährdetes eigenes Recht am Gegenstand ist bezeichnet" !id.isEmpty,
        premise "Das Recht am Verwertungsgegenstand steht im Prüfzeitpunkt gerade dieser Person zu" held [rightAtRiskSource],
        premise "Durch diese Vollstreckung droht der Verlust genau dieses Rechts" danger [rightAtRiskSource]], .bottom)
    | .possession held danger => (.bottom, Guard.all [t.target.isPhysicalThing,
        premise "Diese Person besitzt im Prüfzeitpunkt die betroffene Sache" held [possessionAtRiskSource],
        premise "Durch diese Vollstreckung droht der Person der Verlust ihres Besitzes" danger [possessionAtRiskSource]])
    | .unknown => (gap "Recht am betroffenen Gegenstand und konkrete Verlustgefahr" refs,
        gap "Besitz der betroffenen Sache und konkrete Verlustgefahr" refs)
    | .disputed => (premise "Gefährdetes Recht am Gegenstand ist streitig" .disputed refs,
        premise "Gefährdeter Besitz der Sache ist streitig" .disputed refs)
  (.all [base, right], .all [base, possession])

def ThirdParty.mayRedeem (p : ThirdParty) (c : RedemptionClaim) (t : RedemptionTrigger) : Guard :=
  let (right, possession) := p.bases c t
  .any [right, possession]

def redemptionPowerRules (c : RedemptionClaim) (t : RedemptionTrigger) (p : ThirdParty) : List (Branch String) :=
  let (right, possession) := p.bases c t
  [branch "268-right-holder-can-redeem" (t.refs [rightAtRiskSource]) p.person
      "Die dinglich oder sonst rechtlich zugeordnete, durch Verwertung gefährdete Person darf den Gläubiger befriedigen."
      right (.occurred p.reviewAt),
   branch "268-possessor-can-redeem" (t.refs [possessionAtRiskSource]) p.person
      "Der durch diese Verwertung im Besitz der Sache gefährdete Besitzer darf den Gläubiger befriedigen."
      possession (.occurred p.reviewAt)]

structure ThirdPayment where
  id : String
  trigger : String
  objectId : String
  claim : String
  paidBy : String
  paidTo : String
  actual : Observation := .unknown
  amount : Money
  appliesToThisClaim : Evidence := .unknown
  method : SettlementMethod := .unknown
  deriving Repr

private def ThirdPayment.mode (a : ThirdPayment) (c : RedemptionClaim) (t : RedemptionTrigger) (p : ThirdParty) : Guard :=
  match a.method with
  | .performance effective =>
    premise "Die tatsächlich bewirkte Leistung befriedigt den Gläubiger hinsichtlich dieser Forderung"
      effective (t.refs [rightAtRiskSource, possessionAtRiskSource])
  | .deposit office permissible completed release =>
    let refs := t.refs [depositSource]
    .all [.check "Zuständige Hinterlegungsstelle ist bezeichnet" !office.isEmpty,
      premise "Grund, Gegenstand und Vollzugszuständigkeit der Hinterlegung sind rechtlich bestätigt" permissible refs,
      premise "Gerade diese Hinterlegung für den Gläubiger ist bewirkt" completed refs,
      premise "Die Hinterlegung hat für diese Forderung die einschlägige Befreiungswirkung" release refs]
  | .setoff claim counterCreditor counterDebtor permissible asserted first =>
    let refs := t.refs [setoffSource]
    .all [.check "Dem tatsächlich leistenden Dritten steht eine gesondert bezeichnete Gegenforderung gegen diesen Gläubiger zu"
        (!claim.isEmpty && claim != c.id && counterCreditor == p.person && counterDebtor == c.creditor),
      premise "Rechtlich einschlägige Aufrechnungslage mit dieser Gegenforderung besteht in diesem Betrag" permissible refs,
      premise "Die Aufrechnung ist im bezeichneten Vorgang wirksam erklärt" asserted refs,
      order first a.actual refs]
  | .unknown => gap "Weg und Wirksamkeit der tatsächlichen Drittbefriedigung sind offen" (t.refs [transitionSource])
  | .disputed => premise "Weg und Wirksamkeit der Drittbefriedigung sind streitig" .disputed (t.refs [transitionSource])

def ThirdPayment.legalStart (a : ThirdPayment) : Observation :=
  match a.method with | .setoff _ _ _ _ _ first => first | _ => a.actual

def ThirdPayment.completed (a : ThirdPayment) (c : RedemptionClaim) (t : RedemptionTrigger) (p : ThirdParty) : Guard :=
  let refs := t.refs [rightAtRiskSource, transitionSource]
  .all [p.mayRedeem c t,
    .check "Ablösung führt diese Drittperson gegenüber demselben Gläubiger im geprüften Verwertungsfall durch"
      (!a.id.isEmpty && a.trigger == t.id && a.objectId == t.target.id && a.claim == c.id &&
       a.paidBy == p.person && a.paidTo == c.creditor),
    a.actual.seen c.asOf "Drittbefriedigung ist tatsächlich bewirkt" refs,
    match a.actual.when? with
    | some t => .check "Ablösungsbefugnis und Drittbefriedigung sind für dieselbe Ereignismarke belegt" (sameMoment t p.reviewAt)
    | none => gap "Maßgeblicher Zeitpunkt für die Ablösungsbefugnis bei Drittbefriedigung" refs,
    .check "Angerechneter Betrag und offene Forderung sind in derselben positiven Geldeinheit bestimmt und passen zusammen"
      (a.amount.positive && c.outstandingImmediatelyBeforePayment.positive &&
       a.amount.currencyUnit == c.outstandingImmediatelyBeforePayment.currencyUnit &&
       a.amount.units ≤ c.outstandingImmediatelyBeforePayment.units),
    premise "Forderungsstand unmittelbar vor dem bestimmten Zahlungsvorgang ist rechtlich nachvollzogen"
      c.outstandingAtRelevantTimeEstablished refs,
    premise "Genau der bezeichnete Betrag ist auf diese Forderung anzurechnen" a.appliesToThisClaim refs,
    a.mode c t p]

def redemptionPaymentRules (c : RedemptionClaim) (t : RedemptionTrigger) (p : ThirdParty) (a : ThirdPayment) : List (Branch String) :=
  let actual := a.completed c t p
  let applicableGround := match p.position with
    | .right .. => [rightAtRiskSource]
    | .possession .. => [possessionAtRiskSource]
    | _ => [rightAtRiskSource, possessionAtRiskSource]
  let transfer := Guard.all [actual,
    if c.debtor.isEmpty then gap "Persönlicher Schuldner ist für diesen Forderungsübergang zu bezeichnen" (t.refs [transitionSource])
    else .check "Der Forderungsübergang richtet sich gegen eine vom Ablösenden verschiedene Person" (p.person != c.debtor),
    premise "Die konkret bezeichnete persönliche Forderung besteht gegen diesen Schuldner"
      c.personalClaimAgainstThisDebtorExists (t.refs [transitionSource])]
  [branch "268-third-party-satisfaction-completed-in-amount" (t.refs applicableGround) c.id
      s!"Der Dritte hat den Gläubiger hinsichtlich {a.amount.units} {a.amount.currencyUnit} der konkreten Forderung befriedigt."
      actual a.actual,
   branch "268-third-party-satisfied-by-deposit" (t.refs [depositSource]) c.id
      "Der Dritte hat den Gläubiger durch die bezeichnete wirksame Hinterlegung befriedigt."
      (.all [actual, match a.method with | .deposit .. => .top | _ => .bottom]) a.actual,
   branch "268-third-party-satisfied-by-setoff" (t.refs [setoffSource]) c.id
      "Der Dritte hat den Gläubiger durch die bezeichnete wirksam ausgeübte Aufrechnung befriedigt."
      (.all [actual, match a.method with | .setoff .. => .top | _ => .bottom]) a.actual,
   branch "268-third-party-setoff-legal-start" (t.refs [setoffSource]) c.id
      "Der rechtliche Beginn der Befriedigungswirkung durch Aufrechnung ist von ihrer Geltendmachung zeitlich getrennt."
      (.all [actual, match a.method with | .setoff .. => .top | _ => .bottom]) a.legalStart,
   branch "268-statutory-transfer-in-paid-amount" (t.refs [transitionSource]) c.id
      s!"Die persönliche Forderung gegen {c.debtor} geht im Umfang von {a.amount.units} {a.amount.currencyUnit} auf den leistenden Dritten {p.person} über."
      transfer a.actual,
   branch "268-residual-creditor-claim-protected-against-transfer-prejudice" (t.refs [prioritySource]) c.id
      s!"Der gesetzliche Übergang kann nicht zum Nachteil des Gläubigers im verbleibenden Umfang von {c.outstandingImmediatelyBeforePayment.units - a.amount.units} {a.amount.currencyUnit} geltend gemacht werden."
      (.all [transfer, .check "Ein Rest verbleibt in der geprüften Forderung"
         (a.amount.units < c.outstandingImmediatelyBeforePayment.units)]) a.actual]

inductive ExchangeBasis where
  | completed (a : ThirdPayment)
  | concurrentOffer (amount owed : Money) (legallySufficient : Evidence)
  | partialOnly | unknown | disputed
  deriving Repr

structure ThirdDocumentDemand where
  id : String
  pursuit : String
  mortgage : String
  land : String
  claimant : String
  creditor : String
  requested : Observation := .unknown
  basis : ExchangeBasis
  document : WantedDocument
  deriving Repr

private def RedemptionTrigger.mortgageBinding (t : RedemptionTrigger) (mortgage land : String) : Guard :=
  match t with
  | .ordinaryExecution _ => .bottom
  | .mortgageDemand s _ => .check
      "Anspruch nach § 1150 gehört zu genau dieser Hypothek und diesem Grundstück"
      (mortgage == s.mortgage.id && land == s.mortgage.land.id)

def redemptionDocumentRules (c : RedemptionClaim) (t : RedemptionTrigger) (p : ThirdParty) (d : ThirdDocumentDemand) : List (Branch String) :=
  let letterRefs := [mortgageLetterSource, MortgageOwnerSatisfaction.returnLetterSource]
  let recordsRefs := [mortgageLetterSource, MortgageOwnerSatisfaction.returnRecordsSource]
  let refs := letterRefs ++ [MortgageOwnerSatisfaction.returnRecordsSource]
  let paid := c.outstandingImmediatelyBeforePayment
  let payment := match d.basis with
    | .completed a => Guard.all [a.completed c t p, order a.actual d.requested refs,
        .check "Gläubiger hat vollständige Befriedigung erlangt" (a.amount == paid)]
    | .concurrentOffer amount owed adequate => Guard.all [p.mayRedeem c t,
        match d.requested.when? with
        | some atTime => .check "Befugnis besteht gerade im Zug-um-Zug-Vorgang" (sameMoment p.reviewAt atTime)
        | none => gap "Zeitpunkt des vollständigen Zug-um-Zug-Angebots" refs,
        .check "Angebotener, rechtlich geschuldeter Betrag und Betrag der Prüfakte stimmen überein"
          (amount.positive && amount == owed && owed == paid),
        premise "Angerechneter Gesamtbetrag für dieses Angebot ist festgestellt" c.outstandingAtRelevantTimeEstablished refs,
        premise "Die angebotene vollständige Gegenleistung ist rechtlich ausreichend und konkret zugeordnet" adequate refs]
    | .partialOnly => .bottom
    | .unknown => gap "Vollständige Drittbefriedigung oder rechtlich ausreichendes vollständiges Gegenangebot" refs
    | .disputed => premise "Tatsächliche oder vollständig angebotene Drittbefriedigung ist streitig" .disputed refs
  let scope := Guard.all [t.mortgageBinding d.mortgage d.land,
    .check "Urkundenverlangen betrifft genau den Ablösenden und diesen Verwertungsfall"
      (!d.id.isEmpty && d.pursuit == t.id && d.claimant == p.person && d.creditor == c.creditor),
    d.requested.seen c.asOf "Der Dritte verlangt die bezeichnete Aushändigung" refs, payment]
  let letter := match d.document with
    | .mortgageLetter id issued => Guard.all [
        .check "Der Hypothekenbrief ist konkret identifiziert" !id.isEmpty,
        premise "Der vorhandene Brief betrifft genau die geprüfte Hypothek" issued letterRefs]
    | .unknown => gap "Brief und Zuordnung zur Hypothek sind offen" letterRefs
    | .disputed => premise "Maßgeblicher Hypothekenbrief ist streitig" .disputed letterRefs
    | _ => .bottom
  let records := match d.document with
    | .otherDocument id necessary => Guard.all [.check "Die sonstige Urkunde ist konkret bezeichnet" !id.isEmpty,
        premise "Diese Urkunde ist zur Grundbuchberichtigung oder Hypothekenlöschung erforderlich" necessary recordsRefs]
    | .unknown => gap "Urkunde und Erforderlichkeit im Berichtigungs- oder Löschungsverfahren sind offen" recordsRefs
    | .disputed => premise "Erforderliche Urkunde ist streitig" .disputed recordsRefs
    | _ => .bottom
  [branch "1150-1144-third-party-delivery-of-letter-against-full-satisfaction" letterRefs d.id
      "Gegen volle Befriedigung kann der ablösungsberechtigte Dritte den zugeordneten Hypothekenbrief verlangen."
      (.all [scope, letter]) d.requested,
   branch "1150-1144-third-party-delivery-of-necessary-records-against-full-satisfaction" recordsRefs d.id
      "Gegen volle Befriedigung kann der Dritte die für Grundbuchberichtigung oder Löschung erforderliche Urkunde verlangen."
      (.all [scope, records]) d.requested]

open MortgageOwnerSatisfaction (PartialDocumentation)

private def ThirdPayment.quarterAnchor (a : ThirdPayment) (anchor : SettlementQuarterAnchor) : Observation :=
  match anchor with
  | .outcomeEventIsDecisive => a.actual
  | .legalSetoffTimeIsDecisive => match a.method with | .setoff .. => a.legalStart | _ => .disputed
  | .unknown => match a.method with | .performance _ | .deposit .. => a.actual | _ => .unknown
  | .disputed => .disputed

private def PaidComponent.needsMark (kind : PaidComponent) (payment : Observation) : Guard :=
  let refs := [mortgageEndorsementSource, MortgageOwnerSatisfaction.quarterSource, MortgageOwnerSatisfaction.pursuitCostsSource]
  match kind with
  | .principal => .top
  | .costsSecuredBy1118 => .bottom
  | .interestOrOtherAccessory due actual => .all [
      premise "Zinsen oder sonstige Nebenleistung betreffen gerade den angerechneten Ausschnitt" actual refs,
      match payment, due with
      | .occurred paid, .occurred payable => .check "Fälligkeit liegt später als im Zahlungsquartal und dem folgenden Kalendervierteljahr"
          (afterFollowingQuarter paid.day payable.day)
      | .disputed, _ | _, .disputed => premise "Fälligkeit oder Bezug des maßgeblichen Abrechnungsquartals ist streitig" .disputed refs
      | _, _ => gap "Maßgebliches Zahlungsquartal und Fälligkeitszeitpunkt dieser Nebenleistung" refs]
  | .unknown => gap "Teilbefriedigung betrifft Hauptforderung, Nebenleistung oder § 1118-Kosten" refs
  | .disputed => premise "Art des bezeichneten bezahlten Teils ist streitig" .disputed refs

def redemptionPartialDocumentRules (c : RedemptionClaim) (t : RedemptionTrigger) (p : ThirdParty)
    (a : ThirdPayment) (d : PartialDocumentation) : List (Branch String) :=
  let refs := [mortgageEndorsementSource]
  let part := Guard.all [t.mortgageBinding d.mortgage d.land, a.completed c t p,
    .check "Hypothekenbrief und Teilbefriedigung sind genau diesem Vorgang zugeordnet"
      (!d.letter.isEmpty && a.id == d.settlement),
    premise "Einschlägiger Hypothekenbrief ist erteilt und für den Vorgang maßgeblich" d.letterIssuedAndStillRelevant refs,
    .check "Der Dritte hat diese Forderung nur teilweise befriedigt" (a.amount.units < c.outstandingImmediatelyBeforePayment.units)]
  let component := premise "Betrag dieser Hauptforderung, Nebenleistung oder Kosten ist konkret der Teilbefriedigung zugeordnet"
      d.componentMatchesThisSettlement refs
  let mark := Guard.all [part, component, PaidComponent.needsMark d.specificallyExaminedPart (a.quarterAnchor d.quarterAnchor)]
  let register := match d.purpose with
    | .correction office verified | .deletion office verified => Guard.all [
        .check "Das Grundbuchamt ist eindeutig bezeichnet" !office.isEmpty,
        premise "Das zuständige Grundbuchamt und Zweck der Berichtigung oder Löschung sind festgestellt"
          verified [MortgageOwnerSatisfaction.registerPresentationSource]]
    | .unknown => gap "Vorlage beim Grundbuchamt zur bezeichneten Berichtigung oder Löschung" refs
    | .disputed => premise "Zuständiges Grundbuchamt oder Vorlagezweck ist streitig" .disputed refs
    | _ => .bottom
  let partialLetter := match d.purpose with
    | .partialCertificate office verified => Guard.all [
        .check "Zuständige Stelle zur Herstellung des Teilhypothekenbriefs ist bezeichnet" !office.isEmpty,
        premise "Die Behörde oder Notarin ist bei Herstellung des Teilhypothekenbriefes für den ablösenden Dritten zuständig"
          verified [MortgageOwnerSatisfaction.partialCertificateSource]]
    | .unknown => gap "Vorlage bei der Stelle zur Herstellung des Teilhypothekenbriefs" refs
    | .disputed => premise "Zuständigkeit für den Teilhypothekenbrief ist streitig" .disputed refs
    | _ => .bottom
  [branch "1150-1145-third-party-no-delivery-of-original-letter-on-partial-payment"
      (refs ++ [MortgageOwnerSatisfaction.noReturnOnPartSource]) d.letter
      "Der Dritte kann bei nur teilweiser Befriedigung die Aushändigung des ursprünglichen Briefes nicht verlangen."
      part a.actual,
   branch "1150-1145-third-party-partial-payment-must-be-marked"
      (refs ++ [MortgageOwnerSatisfaction.endorsementSource]) d.letter
      "Der Gläubiger hat die bezeichnete Teilbefriedigung des Dritten auf dem Brief zu vermerken."
      mark a.actual,
   branch "1150-1145-third-party-letter-to-register-for-correction-or-cancellation"
      (refs ++ [MortgageOwnerSatisfaction.registerPresentationSource]) d.letter
      "Der Gläubiger hat den Brief dem zuständigen Grundbuchamt zur Berichtigung oder Löschung vorzulegen."
      (.all [mark, register]) a.actual,
   branch "1150-1145-third-party-letter-for-creation-of-partial-certificate"
      (refs ++ [MortgageOwnerSatisfaction.partialCertificateSource]) d.letter
      "Der Gläubiger hat den Brief der zuständigen Stelle zur Herstellung eines Teilhypothekenbriefs für den Dritten vorzulegen."
      (.all [mark, partialLetter]) a.actual,
   branch "1150-1145-third-party-later-falling-accessory-payment-has-marking-obligation"
      (refs ++ [MortgageOwnerSatisfaction.quarterSource]) d.letter
      "Die Vermerk- und Vorlageregel erstreckt sich auf den entsprechend spät fälligen Zins- oder Nebenleistungsbetrag."
      (.all [mark, match d.specificallyExaminedPart with | .interestOrOtherAccessory .. => .top | _ => .bottom]) a.actual,
   branch "1150-1145-third-party-1118-costs-excluded-from-endorsement"
      (refs ++ [MortgageOwnerSatisfaction.pursuitCostsSource]) d.letter
      "Für den nach § 1118 haftenden Kostenbetrag gilt die Vermerk- und Vorlageregel nicht."
      (.all [part, component, match d.specificallyExaminedPart with | .costsSecuredBy1118 => .top | _ => .bottom]) a.actual]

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

private def happened (month : Std.Time.Month.Ordinal) (date : Std.Time.Day.Ordinal) : Observation :=
  .occurred (day month date)

private def money (cents : Nat) : Money := ⟨cents, "EUR-Cent"⟩

private def m : MortgageRef := ⟨"Hypothek M", ⟨"Grundstück A", .land⟩, "Berta", "Gabriel", "Forderung F", .yes, day 10 15⟩
private def security : ActiveSecurity := ⟨m, happened 1 4, .yes, .yes⟩
private def pursuit : Pursuit := ⟨"Verfolgung W", m.id, m.land.id, m.securedClaim, m.creditor, "Eingetragener Emil",
  happened 3 12, .yes, .yes⟩
private def accessory : EncumberedChattel := ⟨⟨"Pumpe P", .movable⟩, m.land.id, m.id, .accessory .yes .yes,
  happened 1 10, .yes⟩
private def procedure : RealizationMode := .enforcement "Verfahren Z" .yes
private def entry : RegisteredParty := ⟨m.land.id, pursuit.targetedPerson, .yes, .yes⟩
private def defense : OwnerObjection := ⟨"Einwendung E", m.owner, m.id, m.land.id, m.securedClaim, .yes, .yes, .yes⟩

private def ownerCase : OwnerCase := ⟨m, "Mira", .ordinary, .yes⟩
private def earlyGrant : PowerGrant := ⟨"Vereinbarung V", m.id, m.land.id, m.securedClaim, m.owner, m.creditor,
  happened 3 19, .yes, .yes, .both, .yes, .yes⟩
private def eventualMaturity : MortgageMaturity := .dueTowardOwner (happened 4 20) .yes
private def creditorChangedAfterGrant : OwnerCase := { ownerCase with
  mortgage := { m with creditor := "Jetzt Gläubigerin Judith" } }
private def formerCreditorsNotice : MortgageOwnerSatisfaction.MortgageNotice := ⟨"Kündigung N", m.id, m.securedClaim,
  m.land.id, m.creditor, m.owner, happened 3 8, .creditorToActualOwner .yes, .yes, .yes, .yes, .yes⟩
private def maturityAfterFormerCreditorsNotice : MortgageMaturity := .afterNotice formerCreditorsNotice (happened 3 18) .yes

private def claim : RedemptionClaim := ⟨m.securedClaim, m.creditor, m.owner, m.asOf, money 10000, .yes, .yes, .yes⟩
private def directExecution : DirectExecution := ⟨"Verfahren Z", claim.id, claim.creditor, claim.debtor, .thing m.land,
  happened 4 1, .yes, .yes⟩
private def direct : RedemptionTrigger := .ordinaryExecution directExecution
private def demand : LandSatisfactionDemand := ⟨pursuit, m.land.id, .yes, .yes⟩
private def fromLand : RedemptionTrigger := .mortgageDemand security demand
private def thirdParty : ThirdParty := ⟨"Dora", fromLand.id, fromLand.target.id, day 4 5, .yes,
  .right "Nachrangiges Recht R am Grundstück" .yes .yes⟩
private def directThird : ThirdParty := { thirdParty with triggerId := direct.id }
private def possessor : ThirdParty := { thirdParty with person := "Pius", position := .possession .yes .yes }

private def paidPart : ThirdPayment := ⟨"Zahlung Z", fromLand.id, fromLand.target.id, claim.id, thirdParty.person,
  claim.creditor, happened 4 5, money 4000, .yes, .performance .yes⟩
private def paidAll : ThirdPayment := { paidPart with amount := money 10000 }
private def deposited : ThirdPayment := { paidPart with method := .deposit "Hinterlegungsstelle H" .yes .yes .yes }
private def offset : ThirdPayment := { paidPart with
  method := .setoff "Gegenforderung G" thirdParty.person claim.creditor .yes .yes (happened 3 20) }
private def askBrief : ThirdDocumentDemand := ⟨"Anforderung A", fromLand.id, m.id, m.land.id, thirdParty.person,
  claim.creditor, happened 4 10, .completed paidAll, .mortgageLetter "Hypothekenbrief B" .yes⟩
private def askRecords : ThirdDocumentDemand := { askBrief with
  document := .otherDocument "Löschungsbewilligung L" .yes }
private def askWithOffer : ThirdDocumentDemand := { askBrief with
  requested := paidAll.actual
  basis := .concurrentOffer (money 10000) (money 10000) .yes }
private def partialBrief : PartialDocumentation := ⟨paidPart.id, m.id, m.land.id, "Hypothekenbrief B", .yes, .principal,
  .yes, .correction "Grundbuchamt A" .yes, .unknown⟩
private def interestInNextQuarter : PartialDocumentation := { partialBrief with
  specificallyExaminedPart := .interestOrOtherAccessory (happened 9 30) .yes }
private def interestAfterNextQuarter : PartialDocumentation := { partialBrief with
  specificallyExaminedPart := .interestOrOtherAccessory (happened 10 1) .yes }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem coveredObjectAndRealizationRouteAreIndependent :
    has (realizationRules security pursuit (.parcel m.land.id) .outsideEnforcement)
      "1147-satisfaction-from-this-object-is-through-enforcement" = true ∧
    refuted (realizationRules security pursuit (.parcel m.land.id) .outsideEnforcement)
      "1147-actual-measure-follows-enforcement-route" = true ∧
    has (realizationRules security pursuit (.chattel accessory .yes) procedure)
      "1147-actual-measure-follows-enforcement-route" = true ∧
    refuted (realizationRules security pursuit (.chattel accessory .no) procedure)
      "1147-satisfaction-from-this-object-is-through-enforcement" = true ∧
    openBy (realizationRules security pursuit (.chattel accessory .unknown) procedure)
      "1147-actual-measure-follows-enforcement-route" = true ∧
    refuted (realizationRules security { pursuit with inRemUnderThisMortgage := .no } (.parcel m.land.id) procedure)
      "1147-satisfaction-from-this-object-is-through-enforcement" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem registerBenefitAndActualOwnerObjectionCanCoexist :
    (registeredPartyRule security pursuit entry).supported = true ∧
    (ownerObjectionRule security pursuit defense).supported = true ∧
    (registeredPartyRule security pursuit { entry with registeredAtPursuit := .no }).supported = false ∧
    (registeredPartyRule security pursuit { entry with creditorFavour := .no }).supported = false ∧
    (ownerObjectionRule security pursuit { defense with claim := "Fremde Forderung F" }).supported = false ∧
    openBy [ownerObjectionRule security pursuit { defense with actualOwnerAtPursuit := .unknown }]
      "1148-unregistered-actual-owner-can-assert-own-objection" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem bothPreDueProhibitionsUseMaturityAtTheGrant :
    has (preDueGrantRules ownerCase earlyGrant eventualMaturity) "1149-cannot-grant-pre-due-right-to-demand-title" = true ∧
    has (preDueGrantRules ownerCase earlyGrant eventualMaturity)
      "1149-cannot-grant-pre-due-right-to-realize-by-private-sale" = true ∧
    refuted (preDueGrantRules ownerCase { earlyGrant with agreed := happened 5 5 } eventualMaturity)
      "1149-cannot-grant-pre-due-right-to-demand-title" = true ∧
    refuted (preDueGrantRules ownerCase { earlyGrant with purpose := .demandTitleTransfer } eventualMaturity)
      "1149-cannot-grant-pre-due-right-to-realize-by-private-sale" = true ∧
    openBy (preDueGrantRules ownerCase earlyGrant .unknown) "1149-cannot-grant-pre-due-right-to-demand-title" = true ∧
    openBy (preDueGrantRules ownerCase { earlyGrant with completeMaturityAssessment := .no } eventualMaturity)
      "1149-cannot-grant-pre-due-right-to-demand-title" = true ∧
    has (preDueGrantRules creditorChangedAfterGrant earlyGrant eventualMaturity)
      "1149-cannot-grant-pre-due-right-to-demand-title" = true ∧
    has (preDueGrantRules creditorChangedAfterGrant earlyGrant eventualMaturity)
      "1149-cannot-grant-pre-due-right-to-realize-by-private-sale" = true ∧
    refuted (preDueGrantRules creditorChangedAfterGrant earlyGrant maturityAfterFormerCreditorsNotice)
      "1149-cannot-grant-pre-due-right-to-demand-title" = true ∧
    openBy (preDueGrantRules creditorChangedAfterGrant { earlyGrant with creditorAtGrant := .unknown } eventualMaturity)
      "1149-cannot-grant-pre-due-right-to-demand-title" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem mortgageDemandAndDirectExecutionEnableDifferentRedemptionRoutes :
    has (redemptionPowerRules claim fromLand thirdParty) "268-right-holder-can-redeem" = true ∧
    has (redemptionPowerRules claim fromLand possessor) "268-possessor-can-redeem" = true ∧
    has (redemptionPowerRules claim direct directThird) "268-right-holder-can-redeem" = true ∧
    refuted (redemptionPowerRules claim (.ordinaryExecution { directExecution with started := .absent }) directThird)
      "268-right-holder-can-redeem" = true ∧
    refuted (redemptionPowerRules claim (.ordinaryExecution { directExecution with lawfulOwnershipAtRelevantTime := .no }) directThird)
      "268-right-holder-can-redeem" = true ∧
    refuted (redemptionPowerRules claim (.mortgageDemand security { demand with demandsSatisfactionFromThisLand := .no }) thirdParty)
      "268-right-holder-can-redeem" = true ∧
    refuted (redemptionPowerRules claim fromLand { thirdParty with objectId := "Nachbargrundstück B" })
      "268-right-holder-can-redeem" = true ∧
    openBy (redemptionPowerRules claim fromLand { possessor with position := .possession .yes .unknown })
      "268-possessor-can-redeem" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem actualRedemptionTransfersOnlyThePaidClaimAndPreservesTheRest :
    has (redemptionPaymentRules claim fromLand thirdParty paidPart) "268-statutory-transfer-in-paid-amount" = true ∧
    has (redemptionPaymentRules claim fromLand thirdParty paidPart)
      "268-residual-creditor-claim-protected-against-transfer-prejudice" = true ∧
    refuted (redemptionPaymentRules claim fromLand thirdParty paidAll)
      "268-residual-creditor-claim-protected-against-transfer-prejudice" = true ∧
    has (redemptionPaymentRules claim fromLand thirdParty deposited) "268-third-party-satisfied-by-deposit" = true ∧
    has (redemptionPaymentRules claim fromLand thirdParty offset) "268-third-party-satisfied-by-setoff" = true ∧
    eventFor (redemptionPaymentRules claim fromLand thirdParty offset) "268-third-party-setoff-legal-start" = (day 3 20).tick? ∧
    eventFor (redemptionPaymentRules claim fromLand thirdParty offset) "268-third-party-satisfied-by-setoff" = (day 4 5).tick? ∧
    refuted (redemptionPaymentRules claim fromLand thirdParty { paidPart with actual := happened 4 6 })
      "268-statutory-transfer-in-paid-amount" = true ∧
    openBy (redemptionPaymentRules { claim with debtor := "" } fromLand thirdParty paidPart)
      "268-statutory-transfer-in-paid-amount" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem thirdPartyDocumentExchangeAndPartialEndorsementStayDistinct :
    has (redemptionDocumentRules claim fromLand thirdParty askBrief)
      "1150-1144-third-party-delivery-of-letter-against-full-satisfaction" = true ∧
    has (redemptionDocumentRules claim fromLand thirdParty askRecords)
      "1150-1144-third-party-delivery-of-necessary-records-against-full-satisfaction" = true ∧
    has (redemptionDocumentRules claim fromLand thirdParty askWithOffer)
      "1150-1144-third-party-delivery-of-letter-against-full-satisfaction" = true ∧
    refuted (redemptionDocumentRules claim fromLand thirdParty { askBrief with basis := .completed paidPart })
      "1150-1144-third-party-delivery-of-letter-against-full-satisfaction" = true ∧
    refuted (redemptionDocumentRules claim direct directThird { askWithOffer with pursuit := direct.id })
      "1150-1144-third-party-delivery-of-letter-against-full-satisfaction" = true ∧
    has (redemptionPartialDocumentRules claim fromLand thirdParty paidPart partialBrief)
      "1150-1145-third-party-no-delivery-of-original-letter-on-partial-payment" = true ∧
    has (redemptionPartialDocumentRules claim fromLand thirdParty paidPart partialBrief)
      "1150-1145-third-party-letter-to-register-for-correction-or-cancellation" = true ∧
    refuted (redemptionPartialDocumentRules claim fromLand thirdParty paidPart interestInNextQuarter)
      "1150-1145-third-party-partial-payment-must-be-marked" = true ∧
    has (redemptionPartialDocumentRules claim fromLand thirdParty paidPart interestAfterNextQuarter)
      "1150-1145-third-party-later-falling-accessory-payment-has-marking-obligation" = true ∧
    openBy (redemptionPartialDocumentRules claim fromLand thirdParty offset interestInNextQuarter)
      "1150-1145-third-party-partial-payment-must-be-marked" = true := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  { id := "HF-" ++ id, description, findings, asOf := m.asOf.tick? }

def package : Package where
  id := "mortgage-realization-and-redemption"
  title := "Verwertung der Hypothek und Ablösung durch Dritte (§§ 1147–1150, 268 BGB)"
  cases := [
    demo "1147-LAND-IN-ACTUAL-ENFORCEMENT" "Der Gläubiger verfolgt die konkrete Hypothek in einem gesetzlich geprüften Vollstreckungsvorgang hinsichtlich des belasteten Grundstücks."
      (realizationRules security pursuit (.parcel m.land.id) procedure),
    demo "1147-COVERED-ACCESSORY-IN-ENFORCEMENT" "Die seit Januar mitverhaftete Zubehörpumpe gehört bei der konkret geprüften Maßnahme noch zum Haftungsverband."
      (realizationRules security pursuit (.chattel accessory .yes) procedure),
    demo "1147-RELEASED-ACCESSORY" "Die Zubehörpumpe gehörte früher zur Haftung. Der rechtliche Fortbestand im konkret geprüften Verwertungszeitpunkt ist verneint."
      (realizationRules security pursuit (.chattel accessory .no) procedure),
    demo "1147-CONTINUING-COVERAGE-UNRESOLVED" "Der ursprüngliche Haftungsgrund ist belegt. Ob die Pumpe im Verwertungszeitpunkt noch haftet, bleibt offen."
      (realizationRules security pursuit (.chattel accessory .unknown) procedure),
    demo "1147-OTHER-COVERED-ASSET" "Ein weiterer im konkreten Zeitpunkt rechtlich bestimmter Haftungsgegenstand soll im gesetzlich geprüften Vollstreckungsverfahren verwertet werden."
      (realizationRules security pursuit (.otherSecuredAsset "Weiterer Haftungsgegenstand R" .yes) procedure),
    demo "1147-PRIVATE-ARRANGEMENT" "Der Vorgang betrifft das richtige Grundstück. Die in der Akte bezeichnete tatsächliche Handlung erfolgt außerhalb der Zwangsvollstreckung."
      (realizationRules security pursuit (.parcel m.land.id) .outsideEnforcement),
    demo "1147-PERSONAL-DEBT-PURSUIT-ONLY" "Der Gläubiger macht mit diesem Schritt ausschließlich seine persönliche Forderung geltend."
      (realizationRules security { pursuit with inRemUnderThisMortgage := .no } (.parcel m.land.id) procedure),
    demo "1147-PROCEDURAL-SCOPE-OPEN" "Hypothek und belastetes Grundstück sind bestimmt. Rechtliche Einordnung und Voraussetzungen des konkreten Vollstreckungsschritts sind offen."
      (realizationRules security pursuit (.parcel m.land.id) (.enforcement "Verfahren Z" .unknown)),
    demo "1148-REGISTER-FICTION-AND-ACTUAL-OWNER-DEFENSE" "Bei der Geltendmachung durch den Gläubiger ist Emil als Eigentümer eingetragen. Die wirkliche Eigentümerin Berta besitzt eine konkret zugeordnete Einwendung gegen dieselbe Hypothek."
      [registeredPartyRule security pursuit entry, ownerObjectionRule security pursuit defense],
    demo "1148-REGISTRATION-FORTBESTAND-OPEN" "Ob die als Adressat herangezogene Person im Zeitpunkt des konkret geprüften Vorgangs noch eingetragen war, bleibt offen."
      [registeredPartyRule security pursuit { entry with registeredAtPursuit := .unknown }],
    demo "1148-REGISTER-OUTSIDE-CREDITORS-FAVOUR" "Der Eigentümereintrag der Person ist belegt. Die angestrebte Wirkung würde nach der Fallprämisse nur dieser Person selbst zugutekommen."
      [registeredPartyRule security pursuit { entry with creditorFavour := .no }],
    demo "1148-OBJECTION-BELONGS-TO-OTHER-CLAIM" "Die konkret bezeichnete Einwendung der wirklichen Eigentümerin betrifft eine andere Forderung und Hypothekenverfolgung."
      [ownerObjectionRule security pursuit { defense with claim := "Andere Forderung K" }],
    demo "1148-ACTUAL-OWNER-AT-PURSUIT-OPEN" "Die Befugnis wegen der Einwendung ist als Rechtsgrund bezeichnet. Die Eigentümerstellung der anspruchstellenden Person im maßgeblichen Zeitpunkt ist ungeklärt."
      [ownerObjectionRule security pursuit { defense with actualOwnerAtPursuit := .unknown }],
    demo "1149-ONLY-TRANSFER-POWER-BEFORE-DUE" "Die gesicherte Forderung wird gegenüber der Eigentümerin am 20. April fällig. Die Vereinbarung vom 19. März gestattet dem Gläubiger allein, zu seiner Befriedigung Grundstückseigentum zu verlangen."
      (preDueGrantRules ownerCase { earlyGrant with purpose := .demandTitleTransfer } eventualMaturity),
    demo "1149-ONLY-PRIVATE-SALE-POWER-BEFORE-DUE" "Die Vereinbarung vor Fälligkeit bezweckt nur die Befugnis des Gläubigers zur Veräußerung außerhalb eines Zwangsvollstreckungsverfahrens."
      (preDueGrantRules ownerCase { earlyGrant with purpose := .realizeByPrivateSale } eventualMaturity),
    demo "1149-BOTH-POWERS-BEFORE-DUE" "Die Vereinbarung vom März sieht beide Befriedigungsbefugnisse bereits vor Fälligkeit der dinglich gesicherten Forderung gegenüber der Eigentümerin vor."
      (preDueGrantRules ownerCase earlyGrant eventualMaturity),
    demo "1149-AFTER-DUE" "Die im Übrigen gleiche Vereinbarung wird erst am 5. Mai getroffen, nachdem die Forderung gegenüber der Eigentümerin am 20. April fällig geworden ist."
      (preDueGrantRules ownerCase { earlyGrant with agreed := happened 5 5 } eventualMaturity),
    demo "1149-MATURITY-TIMING-OPEN" "Die Einräumungsvereinbarung ist nach Datum und Inhalt bestimmt. Fälligkeit gegenüber der Eigentümerin zum damaligen Zeitpunkt bleibt offen."
      (preDueGrantRules ownerCase earlyGrant .unknown),
    demo "1149-MATURITY-BASES-NOT-COMPLETELY-INVESTIGATED" "Die ausgewählte Fälligkeitsgrundlage lag erst im April vor. Weitere Grundlagen für frühere Fälligkeit sind ausdrücklich noch ungeprüft."
      (preDueGrantRules ownerCase { earlyGrant with completeMaturityAssessment := .no } eventualMaturity),
    demo "1149-CREDITOR-CHANGED-AFTER-GRANT" "Gabriel war im März bei der Rechtseinräumung Gläubiger. Judith erwarb die Hypothek später. Geprüft werden beide Sperren für die ursprüngliche Vereinbarung."
      (preDueGrantRules creditorChangedAfterGrant earlyGrant eventualMaturity),
    demo "1149-MATURITY-AFTER-HISTORICAL-CREDITORS-NOTICE" "Der damalige Gläubiger Gabriel kündigte bereits wirksam und die Fälligkeit war im März vor der Rechtseinräumung eingetreten. Judith erwirbt die Hypothek später."
      (preDueGrantRules creditorChangedAfterGrant earlyGrant maturityAfterFormerCreditorsNotice),
    demo "1149-FORMER-CREDITOR-STATUS-OPEN" "Judith ist heute als Gläubigerin bezeichnet. Ob der bei Rechtseinräumung auftretende Gabriel zum damaligen Zeitpunkt Gläubiger war, bleibt offen."
      (preDueGrantRules creditorChangedAfterGrant { earlyGrant with creditorAtGrant := .unknown } eventualMaturity),
    demo "1150-268-MORTGAGE-DEMAND-FOR-LAND-PROTECTS-RIGHT-HOLDER" "Der Gläubiger verlangt im März Befriedigung aus diesem Grundstück. Am 5. April ist sein Verlangen weiterhin einschlägig und Doras nachrangiges Recht durch die mögliche Verwertung gefährdet."
      (redemptionPowerRules claim fromLand thirdParty),
    demo "1150-268-MORTGAGE-DEMAND-PROTECTS-POSSESSOR" "Der Besitzer des betroffenen Grundstücks ist beim konkreten Grundstücksverlangen unabhängig von einem eigenen nachrangigen Recht durch Besitzverlust gefährdet."
      (redemptionPowerRules claim fromLand possessor),
    demo "1150-268-PERSONAL-DEMAND-ONLY" "Der bezeichnete Gläubiger verlangt Zahlung auf die persönliche Forderung und hat in der Akte keine Befriedigung aus dem Grundstück verlangt."
      (redemptionPowerRules claim (.mortgageDemand security { demand with demandsSatisfactionFromThisLand := .no }) thirdParty),
    demo "1150-268-THREAT-TO-OTHER-PROPERTY" "Die Rechteintragung des Dritten und die Gefahr beziehen sich auf das Nachbargrundstück. Der Gläubiger verlangt Befriedigung aus Grundstück A."
      (redemptionPowerRules claim fromLand { thirdParty with objectId := "Nachbargrundstück B" }),
    demo "1150-268-POSSESSION-LOSS-OPEN" "Pius besitzt das konkrete Grundstück. Die Gefahr, gerade durch die Verwertung den Besitz zu verlieren, ist noch ungeklärt."
      (redemptionPowerRules claim fromLand { possessor with position := .possession .yes .unknown }),
    demo "268-DIRECT-EXECUTION-ACTUALLY-PURSUED" "Der Gläubiger betreibt seit 1. April die Vollstreckung in den betreffenden Gegenstand des Schuldners. Das konkret betroffene Recht Doras ist gefährdet."
      (redemptionPowerRules claim direct directThird),
    demo "268-DIRECT-POSSESSOR" "Der Gläubiger betreibt die Zwangsvollstreckung in die Sache des Schuldners. Ein vom Vollstreckungsschuldner verschiedener Besitzer droht dadurch den Besitz zu verlieren."
      (redemptionPowerRules claim direct { possessor with triggerId := direct.id }),
    demo "268-DIRECT-NO-EXECUTION-YET" "Der Gläubiger hat eine mögliche Vollstreckung angekündigt. Sie ist im konkreten Aktenausschnitt ausdrücklich noch nicht begonnen."
      (redemptionPowerRules claim (.ordinaryExecution { directExecution with started := .absent }) directThird),
    demo "268-DIRECT-TARGET-NOT-OWNED-BY-DEBTOR" "Der konkret bezeichnete Vollstreckungsgegenstand gehört im maßgeblichen Zeitpunkt nachweislich einem anderen als dem Vollstreckungsschuldner."
      (redemptionPowerRules claim (.ordinaryExecution { directExecution with lawfulOwnershipAtRelevantTime := .no }) directThird),
    demo "268-FULL-REDEMPTION-NO-RESIDUAL" "Dora zahlt den rechtlich geschuldeten Gesamtbetrag von 10.000 Cent. Hinsichtlich der geprüften Forderung verbleibt kein offener Rest."
      (redemptionPaymentRules claim fromLand thirdParty paidAll),
    demo "268-PROPORTIONATE-REDEMPTION-AND-RESIDUAL-CLAIM" "Dora bewirkt angerechnete Befriedigung von 4.000 der 10.000 Cent. Die persönliche Forderung besteht gegen die bezeichnete andere Person."
      (redemptionPaymentRules claim fromLand thirdParty paidPart),
    demo "268-ACTUAL-LIBERATING-DEPOSIT" "Dora hinterlegt den bestimmten Betrag wirksam bei der zuständigen Stelle. Die für diese Forderung benötigte Befreiungswirkung ist festgestellt."
      (redemptionPaymentRules claim fromLand thirdParty deposited),
    demo "268-NONLIBERATING-DEPOSIT" "Dora hat tatsächlich hinterlegt. Eine für die konkrete Forderung befreiende Wirkung ist ausdrücklich verneint."
      (redemptionPaymentRules claim fromLand thirdParty { deposited with method := .deposit "Hinterlegungsstelle H" .yes .yes .no }),
    demo "268-EFFECTIVE-OFFSET" "Die zur Ablösung berechtigte Dora erklärt im April wirksam die Aufrechnung mit ihrer eigenen Gegenforderung. Der rechtlich festgestellte Beginn der Aufrechnungslage liegt im März."
      (redemptionPaymentRules claim fromLand thirdParty offset),
    demo "268-COUNTERCLAIM-BELONGS-TO-PERSONAL-DEBTOR" "Die konkret behauptete Gegenforderung gehört dem persönlichen Schuldner. Dora erklärt als Dritte dennoch Aufrechnung mit ihr."
      (redemptionPaymentRules claim fromLand thirdParty
        { offset with method := .setoff "Gegenforderung G" claim.debtor claim.creditor .yes .yes (happened 3 20) }),
    demo "268-EARLIER-RISK-DOES-NOT-PROVE-LATER-ELIGIBILITY" "Die Ablösungsbefugnis und Drittgefährdung sind für den 5. April beurteilt. Die eingetragene tatsächliche Zahlung erfolgt erst am 6. April."
      (redemptionPaymentRules claim fromLand thirdParty { paidPart with actual := happened 4 6 }),
    demo "268-PERSONAL-DEBTOR-IDENTITY-OPEN" "Ablösungsbefugnis und konkret bewirkte Zahlung sind belegt. Die Identität des persönlichen Schuldners ist für den Forderungsübergang offen."
      (redemptionPaymentRules { claim with debtor := "" } fromLand thirdParty paidPart),
    demo "1150-1144-FULL-REDEMPTION-LETTER" "Nach rechtlich festgestellter voller Befriedigung verlangt Dora vom Gläubiger den zugeordneten Hypothekenbrief."
      (redemptionDocumentRules claim fromLand thirdParty askBrief),
    demo "1150-1144-FULL-REDEMPTION-REGISTER-RECORD" "Dora verlangt nach voller Befriedigung die Urkunde, die im geprüften Fall zur Hypothekenlöschung benötigt wird."
      (redemptionDocumentRules claim fromLand thirdParty askRecords),
    demo "1150-1144-QUALIFIED-OFFER-EXCHANGE" "Die im konkreten Moment ablösungsberechtigte Dora bietet die vollständige rechtlich ausreichende Leistung zur gleichzeitigen Übergabe an."
      (redemptionDocumentRules claim fromLand thirdParty askWithOffer),
    demo "1150-1144-ONLY-PART-PAID" "Dora verlangt den ursprünglichen Brief nach bloßer Teilzahlung. Eine darüber hinausgehende Befriedigung oder ein qualifiziertes Angebot ist nicht Teil dieses Vorgangs."
      (redemptionDocumentRules claim fromLand thirdParty { askBrief with basis := .completed paidPart }),
    demo "1150-1144-DIRECT-268-IS-NOT-A-MORTGAGE-DEMAND" "Im Vergleichsfall ist alleinig die unmittelbare Zwangsvollstreckung nach § 268 belegt. Das Dossier enthält kein Befriedigungsverlangen aus einer bestimmten Hypothek."
      (redemptionDocumentRules claim direct directThird { askWithOffer with pursuit := direct.id }),
    demo "1150-1145-PARTIAL-REDEMPTION-PRESENTATION" "Nach Teilzahlung der Hauptforderung durch Dora sind Vermerk und Vorlage zur Grundbuchberichtigung beim zuständigen Amt zu beurteilen."
      (redemptionPartialDocumentRules claim fromLand thirdParty paidPart partialBrief),
    demo "1150-1145-PARTIAL-CERTIFICATE-FOR-THIRD-PARTY" "Dora verlangt Anfertigung eines Teilhypothekenbriefs bei einer hierfür zuständigen Notarin; Zahlung und Hauptforderungsbezug sind belegt."
      (redemptionPartialDocumentRules claim fromLand thirdParty paidPart
        { partialBrief with purpose := .partialCertificate "Zuständige Notarin N" .yes }),
    demo "1150-1145-INTEREST-ON-END-OF-FOLLOWING-QUARTER" "Gezahlt wurde im April; der entsprechend zugeordnete Zinsanteil ist am 30. September fällig."
      (redemptionPartialDocumentRules claim fromLand thirdParty paidPart interestInNextQuarter),
    demo "1150-1145-INTEREST-AFTER-FOLLOWING-QUARTER" "Gezahlt wurde im April; der entsprechend zugeordnete Zinsanteil ist am 1. Oktober fällig."
      (redemptionPartialDocumentRules claim fromLand thirdParty paidPart interestAfterNextQuarter),
    demo "1150-1145-OFFSET-QUARTER-OPEN" "Bei der Teilbefriedigung durch Aufrechnung liegen Aufrechnungslage und Erklärung in zwei verschiedenen Quartalen. Zum rechtlich maßgeblichen Quartal fehlt ein Beleg."
      (redemptionPartialDocumentRules claim fromLand thirdParty offset interestInNextQuarter),
    demo "1150-1145-1118-COSTS-EXCLUSION" "Dora hat festgestellte Rechtsverfolgungskosten befriedigt, für die das Grundstück nach § 1118 haftet."
      (redemptionPartialDocumentRules claim fromLand thirdParty paidPart
        { partialBrief with specificallyExaminedPart := .costsSecuredBy1118 })]

end GermanLegalLean.BGB.MortgageRealizationAndRedemption
