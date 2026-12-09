import GermanLegalLean.Statutes.BGB.DebtAssumption
import GermanLegalLean.Statutes.BGB.SetOff
import GermanLegalLean.Statutes.BGB.MortgageDispositionAndExclusion

namespace GermanLegalLean.BGB.DebtAssumptionEffects

open DebtAssumption (AgreementKey Assumption Ordinary Land Substitution)
open PerformanceBreach (Occurrence Record)

abbrev defenseSource := "bgb.417.1.1.incoming-debtor-may-raise-defenses-from-original-relation"
abbrev counterclaimSource := "bgb.417.1.2.incoming-debtor-may-not-offset-outgoing-debtors-claim"
abbrev internalSource := "bgb.417.2.1.internal-assumption-relation-does-not-give-defenses-against-creditor"
abbrev guaranteeSource := "bgb.418.1.1.guarantees-and-pledges-end-on-assumption"
abbrev mortgagesSource := "bgb.418.1.2.mortgages-follow-consequences-of-waiver"
abbrev consentSource := "bgb.418.1.3.relevant-guarantor-or-property-owner-consent-prevents-effect"
abbrev prioritySource := "bgb.418.2.1.claim-preference-not-assertable-in-incoming-debtors-insolvency"

private def premise (source label : String) (value : Evidence) : Guard := .fact label value [source]

inductive SourceCase where
  | creditorContract (case : Assumption)
  | debtorContract (case : Ordinary)
  | landContract (case : Land)
  deriving Repr

def SourceCase.assumption : SourceCase → Assumption
  | .creditorContract a => a
  | .debtorContract f => f.docket.assumption
  | .landContract f => f.docket.assumption

def SourceCase.substitution : SourceCase → Option Substitution
  | .creditorContract a => a.directResult
  | .debtorContract f => f.substitution
  | .landContract f => f.substitution

def SourceCase.support : SourceCase → Guard
  | .creditorContract a => a.direct
  | .debtorContract f => f.approved
  | .landContract f => .any [f.approved, f.fiction]

inductive EffectPoint where
  | useVerifiedLegalStart (legallyRelevantHere : Evidence)
  | assessedForThisEffect (agreement : AgreementKey) (time : Tick) (legallyAssigned : Evidence)
  | unknown | disputed
  deriving Repr

structure Context where
  sourceCase : SourceCase
  asOf : Tick
  effect : EffectPoint
  deriving Repr

def Context.agreement (c : Context) : AgreementKey := c.sourceCase.assumption.key

def Context.evaluation (c : Context) (source : String) : Option Tick × Guard :=
  let a := c.sourceCase.assumption
  let openEffect := premise source "Der rechtlich maßgebliche Wirkungszeitpunkt gerade dieser vollzogenen Schuldübernahme ist offen" .unknown
  let setPoint (time : Tick) (qualified : Evidence) : Option Tick × Guard :=
    if qualified != .yes then
      (none, premise source "Zeitliche Wirkung der Schuldübernahme ist für diese konkrete Folge festgestellt"
        (if qualified == .no then .unknown else qualified))
    else if a.concluded.atTime ≤ time && time ≤ c.asOf then
      (some time, .all [c.sourceCase.support,
        .check s!"Schuldnerwechsel ist für diese Folge am rechtlich einschlägigen Zeitpunkt t={time} wirksam" true])
    else if time < a.concluded.atTime then
      (none, premise source "Wirkungszeitpunkt liegt vor der frühesten möglichen Vertragsfassung" .disputed)
    else (none, .check "Rechtlich bezeugter Wirkungszeitpunkt liegt erst nach der Bewertung" false)
  match c.sourceCase.substitution with
  | none => (none, openEffect)
  | some s =>
    if s.agreement != a.key || s.outgoing != a.key.oldDebt.debtor || s.incoming != a.key.incomingDebtor ||
        a.obligation.asOf > c.asOf || s.decidedAt > c.asOf then
      (none, openEffect)
    else match c.effect with
      | .useVerifiedLegalStart okay => match s.effectFrom with
        | some start => setPoint start okay
        | none => (none, openEffect)
      | .assessedForThisEffect agreement time proof =>
        if agreement == a.key then setPoint time proof else (none, openEffect)
      | .unknown => (none, openEffect)
      | .disputed => (none, premise source "Wirkungszeitpunkt dieser Schuldübernahme für die bezeichnete Folge ist streitig" .disputed)

inductive DefenseBasis where
  | relationshipCreditorAndOutgoing
  | relationshipIncomingAndOutgoing
  | other | unknown | disputed
  deriving Repr

def DefenseBasis.isOriginal : DefenseBasis → Evidence
  | .relationshipCreditorAndOutgoing => .yes | .other | .relationshipIncomingAndOutgoing => .no
  | .unknown => .unknown | .disputed => .disputed

def DefenseBasis.isInternal : DefenseBasis → Evidence
  | .relationshipIncomingAndOutgoing => .yes | .other | .relationshipCreditorAndOutgoing => .no
  | .unknown => .unknown | .disputed => .disputed

structure Defense where
  agreement : AgreementKey
  id : String
  fromIncoming : String
  againstCreditor : String
  reviewedAt : Tick
  basis : DefenseBasis
  validGroundOfThisLegalRelationship : Evidence := .unknown
  deriving Repr

def Defense.scope (d : Defense) (c : Context) (source : String) : Guard := .all [
  (c.evaluation source).2,
  .check "Geprüfte Einwendung betrifft den Übernehmer, den Gläubiger, die Forderung und ihren beurteilten Zeitpunkt"
    (d.agreement == c.agreement && !d.id.isEmpty && d.fromIncoming == c.agreement.incomingDebtor &&
      d.againstCreditor == c.agreement.oldDebt.creditor && d.reviewedAt == c.asOf),
  premise source "Geprüfter Rechtsgrund ist für genau diese Einwendung im beurteilten Rechtsverhältnis vorhanden"
    d.validGroundOfThisLegalRelationship]

def Defense.mayAssert (d : Defense) (c : Context) : Guard := .all [
  d.scope c defenseSource,
  premise defenseSource "Einwendung beruht auf dem Rechtsverhältnis zwischen Gläubiger und bisherigem Schuldner" d.basis.isOriginal]

def Defense.internalGroundInsufficient (d : Defense) (c : Context) : Guard := .all [
  d.scope c internalSource,
  premise internalSource "Die angeführte Grundlage liegt im internen Rechtsverhältnis der Schuldübernahme" d.basis.isInternal]

inductive CounterclaimHolder where
  | verified (holder : String) (bindingForThisTime : Evidence)
  | unknown | disputed
  deriving Repr

structure CounterclaimReview where
  agreement : AgreementKey
  counterclaim : CreditorDefault.Performance
  queriedBy : String
  assessedAt : Tick
  currentHolder : CounterclaimHolder
  relevantScopeOfThisCounterclaim : Evidence := .unknown
  deriving Repr

def CounterclaimReview.scope (r : CounterclaimReview) (c : Context) : Guard := .all [
  (c.evaluation counterclaimSource).2, r.counterclaim.scope,
  .check "Aufrechnungseinwand betrifft diese Verbindlichkeit, denselben Übernehmer und eine Gegenforderung gegen seinen Gläubiger"
    (r.agreement == c.agreement && r.queriedBy == c.agreement.incomingDebtor && r.assessedAt == c.asOf &&
      r.counterclaim.debtor == c.agreement.oldDebt.creditor),
  premise counterclaimSource "Gegenforderung und rechtlich einschlägiger Umfang sind genau dieser Frage zugeordnet"
    r.relevantScopeOfThisCounterclaim]

def CounterclaimReview.holderIs (r : CounterclaimReview) (party : String) : Guard :=
  match r.currentHolder with
  | .verified holder .yes =>
      if holder.isEmpty then premise counterclaimSource "Rechtlicher Inhaber der Gegenforderung im maßgeblichen Zeitpunkt ist offen" .unknown
      else .check "Rechtlich festgestellter Forderungsinhaber ist die geprüfte Person" (holder == party)
  | .verified _ .disputed | .disputed =>
      premise counterclaimSource "Rechtlicher Inhaber der Gegenforderung im maßgeblichen Zeitpunkt ist streitig" .disputed
  | _ => premise counterclaimSource "Rechtlicher Inhaber der Gegenforderung im maßgeblichen Zeitpunkt ist offen" .unknown

def CounterclaimReview.oldClaimBarred (r : CounterclaimReview) (c : Context) : Guard := .all [
  r.scope c, r.holderIs c.agreement.oldDebt.debtor]

def CounterclaimReview.ownClaimOutsideThisBar (r : CounterclaimReview) (c : Context) : Guard := .all [
  r.scope c, r.holderIs c.agreement.incomingDebtor]

def CounterclaimReview.ordinarySetOffPossible (r : CounterclaimReview) (c : Context) (f : SetOff.Facts) : Guard := .all [
  r.ownClaimOutsideThisBar c,
  .check "Eigenforderung und durch Schuldübernahme konkret zugeordnete Hauptforderung sind die geprüfte Aufrechnungslage"
    (f.current.claims.active == { r.counterclaim with creditor := c.agreement.incomingDebtor } &&
      f.current.claims.passive == { c.agreement.oldDebt with debtor := c.agreement.incomingDebtor } &&
      f.current.atTime == r.assessedAt && f.asOf ≤ c.asOf),
  f.ability]

inductive AccessoryKind where
  | guarantee | pledge | mortgage | shipMortgage | other | unknown | disputed
  deriving BEq, Repr

def AccessoryKind.guaranteeOrPledge : AccessoryKind → Evidence
  | .guarantee | .pledge => .yes | .mortgage | .shipMortgage | .other => .no
  | .unknown => .unknown | .disputed => .disputed

def AccessoryKind.isMortgage : AccessoryKind → Evidence
  | .mortgage | .shipMortgage => .yes | .guarantee | .pledge | .other => .no
  | .unknown => .unknown | .disputed => .disputed

inductive ConsentLimit where
  | atContract (legallyRelevant : Evidence)
  | atLegalEffect (legallyRelevant : Evidence)
  | assessed (time : Tick) (legallyRelevant : Evidence)
  | unknown | disputed
  deriving Repr

def ConsentLimit.bound (l : ConsentLimit) (c : Context) : Option Tick × Guard :=
  let gap := premise consentSource "Rechtlich maßgebliche Grenze der vorherigen Einwilligung in die Übernahme bleibt offen" .unknown
  let verified (time : Tick) (positive : Evidence) :=
    (some time, .all [
      .check "Beurteilte Einwilligungsgrenze liegt im einschlägigen tatsächlichen Bewertungszeitraum"
        (c.sourceCase.assumption.concluded.atTime ≤ time && time ≤ c.asOf),
      premise consentSource "Der bezeichnete Zeitpunkt ist rechtlich die maßgebliche Grenze der Zustimmung für diese Sicherheit"
        (if positive == .no then .unknown else positive)])
  match l with
  | .atContract known => verified c.sourceCase.assumption.concluded.atTime known
  | .atLegalEffect known => match (c.evaluation consentSource).1 with
    | some t => verified t known
    | none => (none, gap)
  | .assessed t known => verified t known
  | .unknown => (none, gap)
  | .disputed => (none, premise consentSource "Grenze der vorherigen Einwilligung ist streitig" .disputed)

structure ResponsiblePerson where
  agreement : AgreementKey
  security : String
  asset : String
  atEffect : Tick
  person : String
  guarantorOrOwnerAtThisEffect : Evidence := .unknown
  deriving Repr

structure ProtectionConsent where
  agreement : AgreementKey
  security : String
  asset : String
  consentingParty : String
  received : Occurrence
  beforeAtSharedTick : Evidence := .unknown
  specificallyAgreesToThisAssumption : Evidence := .unknown
  validAndStillOperativeAtCutoff : Evidence := .unknown
  deriving Repr

structure Accessory where
  agreement : AgreementKey
  id : String
  asset : String
  kind : AccessoryKind
  scopeForThisDebtAndEffectiveInstant : Evidence := .unknown
  timingForThirdPartyEffectsSettled : Evidence := .unknown
  protectedPerson : Option ResponsiblePerson := none
  consentLimit : ConsentLimit := .unknown
  /-- A complete negative consent record covers this security and the
      competent person's consent through the legally relevant cutoff. -/
  consents : Record ProtectionConsent := {}
  deriving Repr

def Accessory.scope (a : Accessory) (c : Context) (source : String) : Guard := .all [
  (c.evaluation source).2,
  .check "Sicherungsrecht ist in genau dieser Schuldübernahme und ihrem Anspruchsumfang bezeichnet"
    (a.agreement == c.agreement && !a.id.isEmpty && (a.kind == .guarantee || !a.asset.isEmpty)),
  premise source "Die geprüfte Sicherheit besteht im Wirkungszeitpunkt für genau diese Forderung"
    a.scopeForThisDebtAndEffectiveInstant,
  premise source "Zeitliche Wirkung gegenüber dieser Sicherungsposition einschließlich möglicher Drittwirkungen ist rechtlich geklärt"
    a.timingForThirdPartyEffectsSettled]

def Accessory.responsible (a : Accessory) (c : Context) (person : ResponsiblePerson) : Guard :=
  let (t, stable) := c.evaluation consentSource
  if person.agreement != a.agreement || person.agreement != c.agreement || person.security != a.id ||
      person.asset != a.asset || t != some person.atEffect then
    premise consentSource "Rechtlich zuständiger Bürge oder Eigentümer des konkret verhafteten Gegenstands ist offen" .unknown
  else .all [stable, .check "Zuständige Person ist konkret bezeichnet" !person.person.isEmpty,
    premise consentSource "Diese Person ist der rechtlich maßgebliche Bürge oder Eigentümer bei genau dieser Schuldübernahme"
      person.guarantorOrOwnerAtThisEffect]

def Accessory.consent (a : Accessory) (c : Context) : Guard :=
  match a.protectedPerson, a.consentLimit.bound c with
  | some owner, (some cutoff, limit) =>
    let subject := Guard.all [a.responsible c owner, limit]
    if subject.established then .all [subject,
      a.consents.guard "Rechtlich beachtliche, vorherige und fortbestehende Einwilligung zu dieser Schuldübernahme"
        [consentSource] fun w => .all [
        .check "Konkrete Einwilligung betrifft dieselbe Schuldübernahme, Sicherheit und zuständige Person"
          (w.agreement == a.agreement && w.security == a.id && w.asset == a.asset && w.consentingParty == owner.person),
        w.received.observed c.asOf "Rechtlich zugegangene Einwilligung zur Schuldübernahme" [consentSource],
        if w.received.atTime == cutoff then
          premise consentSource "Bei gleicher Zeitmarke ist der Zugang vor der maßgeblichen Grenze belegt" w.beforeAtSharedTick
        else .check "Einwilligung geht vor der rechtlichen maßgeblichen Grenze zu" (w.received.atTime < cutoff),
        premise consentSource "Der konkrete Erklärungsinhalt billigt rechtlich diese Übernahme für diese Sicherungsposition"
          w.specificallyAgreesToThisAssumption,
        premise consentSource "Einwilligung ist wirksam und wurde im relevanten Zeitraum nicht wirksam widerrufen"
          w.validAndStillOperativeAtCutoff]]
    else if subject.gaps.any (fun p => p.evidence == .disputed) then
      premise consentSource "Zustimmungsbefugte Person oder rechtlich maßgebliche Grenze sind streitig" .disputed
    else premise consentSource "Die Einwilligungsakte muss am rechtlich einschlägigen Zeitpunkt der zuständigen Person zugeordnet sein" .unknown
  | _, (_, limit) =>
    if limit.gaps.any (fun p => p.evidence == .disputed) then
      premise consentSource "Rechtlich maßgebliche Grenze der Einwilligung ist streitig" .disputed
    else premise consentSource "Zustimmungsbefugte Person und rechtlich maßgeblicher Einwilligungszeitpunkt sind zu bestimmen" .unknown

def Accessory.originalRuleTypes (a : Accessory) : Guard := .any [
  premise guaranteeSource "Bürgschaft oder Pfandrecht" a.kind.guaranteeOrPledge,
  premise mortgagesSource "Hypothek oder Schiffshypothek" a.kind.isMortgage]

def Accessory.ends (a : Accessory) (c : Context) : Guard := .all [
  a.scope c guaranteeSource,
  premise guaranteeSource "Geprüfte Sicherheit ist Bürgschaft oder Pfandrecht" a.kind.guaranteeOrPledge,
  .deny (a.consent c)]

def Accessory.waiverConsequences (a : Accessory) (c : Context) : Guard := .all [
  a.scope c mortgagesSource,
  premise mortgagesSource "Geprüfte Sicherheit ist Hypothek oder Schiffshypothek" a.kind.isMortgage,
  .deny (a.consent c)]

def Accessory.consentExcludesEffect (a : Accessory) (c : Context) : Guard := .all [
  a.scope c consentSource, a.originalRuleTypes, a.consent c]

structure WaiverConsequence where
  agreement : AgreementKey
  security : String
  asset : String
  assessedAtEffect : Tick
  mortgageScope : MortgageDispositionAndExclusion.DispositionSecurityScope := .unknown
  individualLandWaiverConsequenceApplies : Evidence := .unknown
  waiverEffectForRegisteredShipMortgageApplies : Evidence := .unknown
  deriving Repr

def WaiverConsequence.scope (w : WaiverConsequence) (a : Accessory) (c : Context) : Guard := .all [
  a.waiverConsequences c,
  if w.agreement == a.agreement && w.security == a.id && w.asset == a.asset &&
      (c.evaluation mortgagesSource).1 == some w.assessedAtEffect then
    .check "Geprüfte Verzichtswirkung ist genau dieser Schuld, Sicherheit, Sache und ihrem Wirkungszeitpunkt zugeordnet" true
  else premise mortgagesSource "Die konkret maßgebliche Verzichtswirkung ist dieser Sicherheit und Zeit noch nicht zugeordnet" .unknown]

def WaiverConsequence.landOwnerAcquires (w : WaiverConsequence) (a : Accessory) (c : Context) : Guard := .all [
  w.scope a c, .check "Das Regelwerk zur Einzelhypothek am Grundstück ist einschlägig" (a.kind == .mortgage),
  match w.mortgageScope with
  | .individualMortgage => .top
  | .wholeJointMortgage | .parcelOfJointMortgage =>
    premise mortgagesSource "Die zutreffende Rechtsfolge des Verzichts auf die Gesamthypothek oder Teilgrundstücke ist gesondert zu prüfen" .unknown
  | .unknown => premise mortgagesSource "Einzelhypothek oder Gesamthypothek ist nicht bestimmt" .unknown
  | .disputed => premise mortgagesSource "Einzelhypothek oder Gesamthypothek ist streitig" .disputed,
  premise mortgagesSource "Die geprüfte hypothetische Einzel-Verzichtswirkung weist dem Eigentümer die Hypothekenposition zu"
    w.individualLandWaiverConsequenceApplies,
  match a.protectedPerson with
  | some owner => a.responsible c owner
  | none => premise mortgagesSource "Eigentümer beim rechtlich maßgeblichen Zeitpunkt bleibt offen" .unknown]

def WaiverConsequence.shipMortgageEnds (w : WaiverConsequence) (a : Accessory) (c : Context) : Guard := .all [
  w.scope a c, .check "Geprüft ist die Schiffshypothek mit dem Erlöschenszweig aus § 57 Absatz 2 SchRG" (a.kind == .shipMortgage),
  premise mortgagesSource "Die gesetzliche Verzichtswirkung nach § 57 Absatz 2 SchRG ist für den konkreten Schiffssicherungsumfang rechtlich bezeugt"
    w.waiverEffectForRegisteredShipMortgageApplies]

structure InsolvencyProcedure where
  id : String
  estateOwner : String
  observedOpening : Occurrence
  relevantPendingProceeding : Evidence := .unknown
  deriving Repr

structure InsolvencyPreference where
  agreement : AgreementKey
  preference : String
  relatesToOldDebtInsolvency : Evidence := .unknown
  procedure : InsolvencyProcedure
  deriving Repr

def InsolvencyPreference.unavailable (p : InsolvencyPreference) (c : Context) : Guard := .all [
  (c.evaluation prioritySource).2,
  .check "Das beanspruchte Vorzugsrecht gehört zu genau dieser Verbindlichkeit und das Verfahren zum Übernehmer"
    (p.agreement == c.agreement && !p.preference.isEmpty && !p.procedure.id.isEmpty &&
      p.procedure.estateOwner == c.agreement.incomingDebtor),
  p.procedure.observedOpening.observed c.asOf "Tatsächlich eröffnetes Insolvenzverfahren" [prioritySource],
  premise prioritySource "Vorzugsrecht stammt aus der beurteilten Altverbindlichkeit und gilt für den Insolvenzfall"
    p.relatesToOldDebtInsolvency,
  premise prioritySource "Das bezeichnete Insolvenzverfahren ist im Prüfzeitpunkt das für diese Frage beachtliche Verfahren"
    p.procedure.relevantPendingProceeding]

private def finding (c : Context) (id subject outcome : String) (refs : List String) (condition : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id, refs, c.agreement.label ++ " · " ++ subject, outcome, condition, if condition.established then time else none⟩

def Defense.rules (d : Defense) (c : Context) : List (Branch String) :=
  [finding c "incoming-may-raise-original-defense" d.id
     "Der Übernehmer kann die konkret belegte Einwendung aus dem Rechtsverhältnis des bisherigen Schuldners mit dem Gläubiger entgegenhalten."
     [defenseSource] (d.mayAssert c) (some c.asOf),
   finding c "internal-assumption-relation-does-not-give-defense-against-creditor" d.id
     "Die nur auf das Verhältnis zwischen Übernehmer und bisherigem Schuldner gestützte Einwendung kann nicht gegenüber dem Gläubiger hergeleitet werden."
     [internalSource] (d.internalGroundInsufficient c) (some c.asOf)]

def CounterclaimReview.rules (r : CounterclaimReview) (c : Context) (f : Option SetOff.Facts := none) : List (Branch String) :=
  [finding c "counterclaim-of-outgoing-debtor-not-usable-by-incoming-debtor" r.counterclaim.obligation
      "Der Übernehmer kann die im maßgeblichen Zeitpunkt dem bisherigen Schuldner zustehende Gegenforderung nicht aufrechnen."
      [counterclaimSource] (r.oldClaimBarred c) (some c.asOf),
   finding c "earlier-debtors-counterclaim-bar-does-not-cover-verified-own-claim" r.counterclaim.obligation
      "Die eigene Gegenforderung des Übernehmers fällt aus dem besonderen Sperrtatbestand für die Forderung des bisherigen Schuldners heraus."
      [counterclaimSource] (r.ownClaimOutsideThisBar c) (some c.asOf),
   finding c "ordinary-set-off-path-for-verified-own-counterclaim" r.counterclaim.obligation
      "Die im maßgeblichen Umfang eigene Gegenforderung erfüllt die für genau dieses Forderungspaar geprüften Voraussetzungen zur Aufrechnung."
      [counterclaimSource, SetOff.demandSource] (match f with
        | some offset => r.ordinarySetOffPossible c offset
        | none => premise counterclaimSource "Eigenständige Aufrechnungslage zur eigenen Forderung muss geprüft werden" .unknown) (some c.asOf)]

def Accessory.rules (a : Accessory) (c : Context) (waiver : Option WaiverConsequence := none) : List (Branch String) :=
  let event := (c.evaluation consentSource).1
  let applies label := premise mortgagesSource label .unknown
  let acquires := match waiver with
    | none => applies "Konkrete gesetzliche Verzichtswirkung der Hypothekenposition ist noch zuzuordnen"
    | some w => w.landOwnerAcquires a c
  let ship := match waiver with
    | none => applies "Die entsprechende Verzichtswirkung an der Schiffshypothek ist rechtlich zuzuordnen"
    | some w => w.shipMortgageEnds a c
  let ownerText := match a.protectedPerson with | some p => p.person | none => "der zuständige Eigentümer"
  [finding c "guarantee-or-pledge-extinguished-on-effective-assumption" a.id
      "Die konkret zugeordnete Bürgschaft oder das Pfandrecht erlischt infolge der wirksamen Schuldübernahme."
      [guaranteeSource] (a.ends c) event,
   finding c "mortgage-effects-as-in-statutory-waiver" a.id
      "Für die bezeichnete Hypothek oder Schiffshypothek tritt die rechtliche Folge wie bei einem Verzicht des Gläubigers ein."
      [mortgagesSource] (a.waiverConsequences c) event,
   finding c "waiver-consequence-gives-individual-mortgage-position-to-owner" a.id
      s!"Die auf den Einzelfall bezogene gesetzliche Verzichtswirkung weist die Einzelhypothekenposition {ownerText} zu."
      [mortgagesSource, MortgageDispositionAndExclusion.waiverAcquisitionSource] acquires event,
   finding c "waiver-consequence-extinguishes-ship-mortgage" a.id
      "Die als Verzichtswirkung bezeugte rechtliche Folge nach § 57 Absatz 2 SchRG ist das Erlöschen dieser Schiffshypothek."
      [mortgagesSource] ship event,
   finding c "consent-by-proper-guarantor-or-owner-displaces-security-effect" a.id
      "Die zugeordnete wirksame Einwilligung des zuständigen Bürgen oder Gegenstandseigentümers schließt für diese Sicherheit die gesetzlichen Folgen dieser Übernahme aus."
      [consentSource] (a.consentExcludesEffect c) event]

def InsolvencyPreference.rules (p : InsolvencyPreference) (c : Context) : List (Branch String) :=
  [finding c "insolvency-preference-unavailable-in-incoming-debtors-proceeding" p.preference
      "Das konkret an die Forderung geknüpfte Insolvenzvorzugsrecht kann im beurteilten Verfahren über das Vermögen des Übernehmers nicht geltend gemacht werden."
      [prioritySource] (p.unavailable c) (some c.asOf)]

namespace Examples

private def dated (label : String) (t : Tick) : Occurrence := ⟨label, t, .yes⟩
private def recorded (a : α) : Record α := ⟨some a, .yes⟩
private def absent : Record α := ⟨none, .yes⟩
private def unresolved (g : Guard) : Bool := !g.established && !(g.established false)

private def debt : CreditorDefault.Performance :=
  ⟨"Zahlungsanspruch Z", "Zahlungsbetrag", "Schuldverhältnis Z", "Mina", "Jara"⟩
private def key : AgreementKey := ⟨debt, "Theo", "Schuldübernahme Z", "Fassung A"⟩
private def matter : PerformancePlaceAndTime.Case :=
  ⟨debt, dated "Entstehung der Verbindlichkeit" 2, 45, .yes, .yes⟩
private def direct : Assumption := ⟨matter, key, dated "Schuldübernahme wirksam vereinbart" 20, .creditorAndIncoming, .yes, .yes⟩
private def c : Context := ⟨.creditorContract direct, 55, .useVerifiedLegalStart .yes⟩

private def originating : Defense := ⟨key, "Einrede D1", "Theo", "Jara", 55, .relationshipCreditorAndOutgoing, .yes⟩
private def internal : Defense := { originating with id := "Einwendung I1", basis := .relationshipIncomingAndOutgoing }
private def counterclaim : CreditorDefault.Performance :=
  ⟨"Rückzahlungsanspruch R", "Rückzahlung", "Erstattung R", "Jara", "Mina"⟩
private def old : CounterclaimReview := ⟨key, counterclaim, "Theo", 55, .verified "Mina" .yes, .yes⟩
private def currentlyOwn : CounterclaimReview := { old with currentHolder := .verified "Theo" .yes }

private def current : SetOff.Position :=
  ⟨⟨{ counterclaim with creditor := "Theo" }, { debt with debtor := "Theo" }⟩, 55, .yes, .yes, .yes, .yes, .yes, .no, .no, .yes⟩
private def offset : SetOff.Facts := ⟨"Aufrechnung", "Der Übernehmer hat die Forderung wirksam erworben.", current,
  55, .yes, none, none, none⟩

private def guarantor : ResponsiblePerson := ⟨key, "B1", "", 20, "Niyaz", .yes⟩
private def guarantee : Accessory := ⟨key, "B1", "", .guarantee, .yes, .yes, some guarantor, .atContract .yes, absent⟩
private def approval : ProtectionConsent :=
  ⟨key, "B1", "", "Niyaz", dated "Frühere Einwilligung des Bürgen" 17, .unknown, .yes, .yes⟩
private def pledged : Accessory :=
  ⟨key, "Pfand P1", "Druckerpresse", .pledge, .yes, .yes,
    some ⟨key, "Pfand P1", "Druckerpresse", 20, "Beate", .yes⟩, .atLegalEffect .yes, absent⟩

private def pledgeConsent : ProtectionConsent :=
  ⟨key, pledged.id, pledged.asset, "Beate", dated "Einwilligung der jetzigen Eigentümerin" 18, .unknown, .yes, .yes⟩

private def mortgage : Accessory :=
  ⟨key, "Hypothek HP", "Grundstück J", .mortgage, .yes, .yes,
    some ⟨key, "Hypothek HP", "Grundstück J", 20, "Beate", .yes⟩, .atContract .yes, absent⟩
private def ship : Accessory :=
  ⟨key, "Schiffshypothek SH", "Schiff S", .shipMortgage, .yes, .yes,
    some ⟨key, "Schiffshypothek SH", "Schiff S", 20, "Beate", .yes⟩, .atContract .yes, absent⟩
private def landWaiver : WaiverConsequence := ⟨key, mortgage.id, mortgage.asset, 20, .individualMortgage, .yes, .unknown⟩
private def shipWaiver : WaiverConsequence := ⟨key, ship.id, ship.asset, 20, .unknown, .unknown, .yes⟩

private def approvedAgreement : Ordinary :=
  let a := { direct with path := .outgoingAndIncoming }
  let n : DebtAssumption.Notification :=
    ⟨key, "Mitteilung M", "Mina", "Jara", dated "Zugang der bezeichneten Mitteilung" 24, .yes, .unknown⟩
  let consent : DebtAssumption.Decision :=
    ⟨key, "Genehmigung A", "Jara", "Theo", .approval, dated "Genehmigung in t37" 37, .yes, .unknown, .unknown⟩
  ⟨⟨a, absent, recorded consent, absent, .unknown, .default184 .yes⟩, recorded n, absent, .yes, .yes, .yes⟩

private def laterEffect : Context :=
  ⟨.debtorContract approvedAgreement, 55, .assessedForThisEffect key 37 .yes⟩

private def priority : InsolvencyPreference :=
  ⟨key, "Insolvenzvorzug VP", .yes, ⟨"Verfahren I", "Theo", dated "Eröffnung des Verfahrens" 37, .yes⟩⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

theorem defensesKeepTheExistingRelationshipAndTheInternalArrangementSeparate :
  (originating.mayAssert c).established ∧ (originating.internalGroundInsufficient c).established false ∧
  (internal.mayAssert c).established false ∧ (internal.internalGroundInsufficient c).established ∧
  (({ originating with againstCreditor := "Xenia" }).mayAssert c).established false ∧
  unresolved (({ originating with reviewedAt := 40 }).mayAssert { c with asOf := 40 }) ∧
  unresolved (originating.mayAssert { c with
    sourceCase := .creditorContract { direct with meantSubstitutionOfDebtor := .unknown }
  }) := by decide

theorem counterclaimOwnershipAndOrdinaryOffsetRequirementsAreIndependent :
  (old.oldClaimBarred c).established ∧ (old.ownClaimOutsideThisBar c).established false ∧
  (currentlyOwn.oldClaimBarred c).established false ∧ (currentlyOwn.ownClaimOutsideThisBar c).established ∧
  (currentlyOwn.ordinarySetOffPossible c offset).established ∧
  (currentlyOwn.ordinarySetOffPossible c { offset with current := { current with otherDefenseOnActive := .yes } }).established false ∧
  unresolved (({ old with currentHolder := .verified "Theo" .no }).oldClaimBarred c) := by decide

theorem releaseAndConsentDependOnTheActualSecurityAndCompetentPerson :
  (guarantee.ends c).established ∧
  (({ guarantee with consents := recorded approval }).consentExcludesEffect c).established ∧
  (({ guarantee with consents := recorded approval }).ends c).established false ∧
  (({ guarantee with consents := recorded { approval with security := "B2" } }).ends c).established ∧
  (({ pledged with consents := recorded { pledgeConsent with consentingParty := "Frühere Eigentümerin" } }).ends c).established ∧
  (({ pledged with consents := recorded pledgeConsent }).consentExcludesEffect c).established ∧
  unresolved (({ pledged with protectedPerson := some ⟨key, pledged.id, pledged.asset, 18, "Beate", .yes⟩ }).ends c) ∧
  unresolved (({ guarantee with consents := {} }).ends c) := by decide

theorem consentHasItsOwnEarlierLimitAndCanBeWithdrawn :
  (({ guarantee with consents := recorded { approval with received := dated "Nach der Rechtsgrenze" 21 } }).ends c).established ∧
  (({ guarantee with consents := recorded { approval with validAndStillOperativeAtCutoff := .no } }).ends c).established ∧
  unresolved (({ guarantee with consents := recorded { approval with received := dated "Gleiche grobe Zeitmarke" 20 } }).ends c) ∧
  (({ guarantee with consents := recorded { approval with received := dated "Gleiche Zeitmarke" 20, beforeAtSharedTick := .yes } }).consentExcludesEffect c).established ∧
  unresolved (({ guarantee with consentLimit := .unknown }).ends c) := by decide

theorem deemedWaiverUsesDistinctLandAndShipConsequencesWithoutActualWaiver :
  (mortgage.waiverConsequences c).established ∧ (mortgage.ends c).established false ∧
  (landWaiver.landOwnerAcquires mortgage c).established ∧
  (shipWaiver.shipMortgageEnds ship c).established ∧
  (shipWaiver.landOwnerAcquires ship c).established false ∧
  unresolved (({ landWaiver with mortgageScope := .wholeJointMortgage }).landOwnerAcquires mortgage c) ∧
  unresolved (({ landWaiver with security := "Andere Sicherheit" }).landOwnerAcquires mortgage c) := by decide

theorem earlierOwnershipAloneDoesNotDecideASeparatelyAssessedTimeOfEffect :
  (approvedAgreement.substitution.map (·.decidedAt)) = some 37 ∧
  (approvedAgreement.substitution.map Substitution.effectFrom) = some (some 20) ∧
  unresolved (pledged.ends laterEffect) ∧
  (({ pledged with protectedPerson := some ⟨key, pledged.id, pledged.asset, 37, "Beate", .yes⟩ }).ends laterEffect).established := by decide

theorem priorityBarBindsTheActualInsolvencyOfTheIncomingDebtor :
  (priority.unavailable c).established ∧
  (({ priority with procedure := { priority.procedure with estateOwner := "Mina" } }).unavailable c).established false ∧
  (({ priority with procedure := { priority.procedure with observedOpening := dated "Erst später eröffnet" 60 } }).unavailable c).established false ∧
  unresolved (({ priority with procedure := { priority.procedure with relevantPendingProceeding := .unknown } }).unavailable c) := by decide

private def demo (id description : String) (rules : List (Branch String)) : PackageCase :=
  ⟨"dae-" ++ id, description, rules, some c.asOf, [], []⟩

def cases : List PackageCase := [
  demo "defense-original-relationship" "Theo hat die Verbindlichkeit tatsächlich übernommen. Die geltend gemachte Einwendung besteht im Verhältnis der Gläubigerin Jara zur früheren Schuldnerin Mina."
    (originating.rules c),
  demo "internal-counterpart" "Die geprüfte Einwendung hat nur im internen Übernahmeverhältnis zwischen Mina und Theo eine Rechtsgrundlage."
    (internal.rules c),
  demo "wrong-defense-creditor" "Die konkret bezeichnete Einwendung richtet sich gegen eine andere Person als die Gläubigerin der übernommenen Schuld."
    (({ originating with againstCreditor := "Xenia" }).rules c),
  demo "unproved-assumption-no-automatic-defense" "Ob eine Schuldnerauswechslung rechtlich vereinbart wurde, ist offen. Die originäre Einwendung kann im Übernahmezweig nicht abschließend zugeordnet werden."
    (originating.rules { c with sourceCase := .creditorContract { direct with meantSubstitutionOfDebtor := .unknown } }),
  demo "old-debtors-counterclaim" "Die Gegenforderung steht im Auswertungszeitpunkt noch der früheren Schuldnerin Mina zu."
    (old.rules c),
  demo "new-debtors-own-counterclaim" "Die Gegenforderung wurde Theo unabhängig wirksam zugeordnet. Die Voraussetzungen der eigenen Aufrechnungslage sind für dieses Paar separat belegt."
    (currentlyOwn.rules c (some offset)),
  demo "counterclaim-holder-unresolved" "Wer die in Rede stehende Gegenforderung zur maßgeblichen Zeit rechtlich innehatte, bleibt offen."
    (({ old with currentHolder := .unknown }).rules c),
  demo "guarantee-ceases" "Die Bürgschaft besteht im maßgeblichen Zeitpunkt für diese Schuld. Die beurteilte Akte weist keine wirksame vorherige Einwilligung des Bürgen aus."
    (guarantee.rules c),
  demo "guarantor-approved" "Niyaz hat als zuständiger Bürge vor der maßgeblichen Rechtszeit wirksam in die konkrete Schuldübernahme eingewilligt."
    (({ guarantee with consents := recorded approval }).rules c),
  demo "guarantor-approves-other-guarantee" "Der Einwilligungsbeleg bezeichnet eine andere Bürgschaft. Die vollständig zum relevanten Zeitpunkt erhobene Akte weist keine für diese Bürgschaft wirksame Einwilligung aus."
    (({ guarantee with consents := recorded { approval with security := "B2" } }).rules c),
  demo "pledge-former-owner-consent" "Die jetzige Eigentümerin der belasteten Sache wurde zum Rechtszeitpunkt festgestellt. Die frühere Eigentümerin hat eingewilligt, die jetzige nach vollständiger Akte nicht."
    (({ pledged with consents := recorded { pledgeConsent with consentingParty := "Frühere Eigentümerin" } }).rules c),
  demo "pledge-current-owner-consent" "Die Eigentümerin der konkret verhafteten Druckerpresse hat zum rechtlich maßgeblichen Zeitpunkt wirksam vorher eingewilligt."
    (({ pledged with consents := recorded pledgeConsent }).rules c),
  demo "pledge-owner-record-other-time" "Die Eigentumsakte ist auf t18 beschränkt. Welche Person im hier rechtlich maßgeblichen Zeitpunkt t20 zustimmen konnte, bleibt offen."
    (({ pledged with protectedPerson := some ⟨key, pledged.id, pledged.asset, 18, "Beate", .yes⟩ }).rules c),
  demo "approval-retrospective-separate-property-time" "Die Schuldübernahme wurde t37 genehmigt und ist für die Schuldnerposition auf t20 zurückbezogen. Für die bezeichnete dingliche Folge ist ein eigener rechtlich bezeugter Zeitpunkt t37 maßgeblich. Eine hierfür passende Eigentumsakte fehlt."
    (pledged.rules laterEffect),
  demo "consent-too-late" "Die abgesehen vom Zugang sonst einschlägige Einwilligung geht erst nach der maßgeblichen Grenze zu."
    (({ guarantee with consents := recorded { approval with received := dated "Einwilligung zu spät" 21 } }).rules c),
  demo "revoked-before-relevant-time" "Die frühere Einwilligung des Bürgen ist vor der maßgeblichen Grenze wirksam widerrufen worden."
    (({ guarantee with consents := recorded { approval with validAndStillOperativeAtCutoff := .no } }).rules c),
  demo "individual-land-mortgage-as-waiver" "Die Hypothek erfasst ein einzelnes Grundstück. Das Schuldübernahmegesetz führt zur im Fall zutreffend bezeugten Verzichtswirkung zugunsten der Eigentümerin."
    (mortgage.rules c (some landWaiver)),
  demo "joint-mortgage-consequences-open" "Die Wirkungen eines Verzichts auf die einschlägige Gesamthypothek erfordern eine gesonderte Prüfung des dinglichen Sachverhalts."
    (mortgage.rules c (some { landWaiver with mortgageScope := .wholeJointMortgage })),
  demo "ship-mortgage-as-waiver" "Die eingetragene Schiffshypothek erlischt nach der für diesen Haftungsausschnitt maßgeblichen Rechtsfolge des Verzichts."
    (ship.rules c (some shipWaiver)),
  demo "priority-new-debtor-estate" "Im beurteilten Insolvenzverfahren über das Vermögen von Theo wird der gesetzlich zugeordnete Vorrang der Altverbindlichkeit geprüft."
    (priority.rules c),
  demo "priority-other-estate" "Das Insolvenzverfahren betrifft das Vermögen der früheren Schuldnerin Mina."
    (({ priority with procedure := { priority.procedure with estateOwner := "Mina" } }).rules c),
  demo "priority-procedure-open" "Eröffnung und Eigentümer des betroffenen Vermögens sind belegt. Ob das Verfahren im Bewertungszeitpunkt für die bezeichnete Frage noch maßgeblich war, ist ungeklärt."
    (({ priority with procedure := { priority.procedure with relevantPendingProceeding := .unknown } }).rules c)]

end Examples

def package : Package := ⟨"debt-assumption-effects", "Einwendungen und Sicherungen nach Schuldübernahme (§§ 417–418 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.DebtAssumptionEffects
