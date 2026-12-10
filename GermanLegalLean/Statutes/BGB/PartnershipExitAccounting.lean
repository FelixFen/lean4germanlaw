import GermanLegalLean.Statutes.BGB.PartnershipMemberExit
import GermanLegalLean.Statutes.BGB.PartnershipMemberContributions

namespace GermanLegalLean.BGB.PartnershipExitAccounting

open PartnershipMemberExit (Review)
open PartnershipMembershipTermination (MemberKey)
open PartnershipPartnerLiability (Matter Debt Exposure)
open PartnershipMemberContributions (QuotaReview)
open PartnershipChangesAndAssets (TerminalDeparture ExitRule PenultimateExitReview exitRulesSource)
open PerformanceBreach (Occurrence)
open PaidBusinessManagement (fact gap ordered chronology)
open Std.Internal (Rat)
open Obligations (Datum)

abbrev releaseSource := "bgb.728.1.1.default-duty-to-release-the-former-member-from-company-liability"
abbrev paymentSource := "bgb.728.1.1.default-duty-to-pay-an-appropriate-compensation"
abbrev securitySource := "bgb.728.1.2.security-instead-of-release-for-undue-company-debt"
abbrev valuationSource := "bgb.728.2.1.estimate-the-value-of-the-interest-if-required"
abbrev deficitSource := "bgb.728a.0.1.former-member-bears-asset-deficit-by-profit-and-loss-share"

structure AccountKey where
  membership : MemberKey
  departed : String
  departureTime : Tick
  deriving BEq, Repr

def AccountKey.matches (k : AccountKey) (r : Review) (m : Matter) : Guard :=
  let event : Occurrence := ⟨k.departed,k.departureTime,.yes⟩
  r.verifiedAt m k.membership event

inductive SettlementParty where
  | continuingSociety (account : AccountKey) (continuesOnThisExit : Evidence)
  | soleSuccessor (terminal : TerminalDeparture) (scope : PenultimateExitReview) (remaining : String)
  | unknown | disputed
  deriving Repr

def SettlementParty.name (p : SettlementParty) (k : AccountKey) : String :=
  match p with
  | .continuingSociety .. => k.membership.society.company
  | .soleSuccessor _ _ remaining => remaining
  | .unknown | .disputed => "noch ungeklärter Rechtsträger"

def SettlementParty.sources (p : SettlementParty) (source : String) : List String :=
  match p with
  | .soleSuccessor .. => [source,exitRulesSource]
  | _ => [source]

def SettlementParty.assigned (p : SettlementParty) (k : AccountKey) (r : Review) (m : Matter)
    (rule : ExitRule) (exactRightOrDuty source : String) : Guard := .all [
  k.matches r m,
  match p with
  | .continuingSociety actual continued => .all [
    .check "Fortbestand gehört zum konkret geprüften Austritt in dieser Gesellschaft" (actual == k),
    fact source "Dieselbe Gesellschaft besteht nach dem konkreten Ausscheiden rechtlich fort" continued]
  | .soleSuccessor ends scope remaining => .all [
    r.terminalHandoff m ends remaining,
    .check "Der für den vorletzten Gesellschafter konkret geprüfte Ausscheidensumfang und der bleibende Rechtsträger sind zugeordnet"
      (scope.ref == k.membership.society && scope.departed == k.membership.member && scope.forDeparture == k.departed &&
        scope.preciselyAssignedRightOrDuty == exactRightOrDuty && remaining != k.membership.member),
    scope.appliesToTerminal ends m.company remaining rule]
  | .unknown => gap source "Fortbestehende Gesellschaft oder konkret nach § 712a zugeordneter verbleibender Gesellschafter"
  | .disputed => fact source "Rechtlich maßgeblicher Rechtsträger nach diesem Ausscheiden ist streitig" .disputed]

inductive Remedy where | release | compensation | deficit
  deriving BEq, Repr

structure Terms where
  account : AccountKey
  subject : Remedy
  examinedInstrument : String
  confirmsNoApplicableDifferentAgreement : Evidence := .unknown
  deriving Repr

def Terms.usesStatute (t : Terms) (k : AccountKey) (remedy : Remedy) (source : String) : Guard :=
  if t.account != k || t.subject != remedy || t.examinedInstrument.isEmpty then
    gap source "Vertragsprüfung betrifft diese Mitgliedschaft und genau die beurteilte Folge ihres Ausscheidens"
  else fact source "Die konkret geprüfte Vertragslage lässt für diesen Ausschnitt die gesetzliche Rechtsfolge gelten"
    t.confirmsNoApplicableDifferentAgreement

structure Amount where
  units : Rat
  currency : String
  deriving BEq, Repr

structure LiabilityAtExit where
  account : AccountKey
  exposure : Exposure
  priorAssessmentAt : Tick
  debtStillPersonallyConcernsThisFormerPartner : Evidence := .unknown
  beforeDepartureAtSameMarker : Evidence := .unknown
  deriving Repr

def LiabilityAtExit.bound (a : LiabilityAtExit) (k : AccountKey) (r : Review) (m : Matter) : Guard :=
  let s := releaseSource
  .all [k.matches r m,
    .check "Die konkrete historische persönliche Haftung betrifft genau den Ausgeschiedenen, dieselbe Gesellschaft und den beurteilten Austritt"
      (a.account == k && a.exposure.party == k.membership.member && a.exposure.debt.key.company == k.membership.society),
    (if a.priorAssessmentAt == k.departureTime then
      fact s "Belegte persönliche Haftung lag bei gleicher Zeitmarke unmittelbar vor dem Austritt vor" a.beforeDepartureAtSameMarker
    else .check "Die individuell bestätigte persönliche Haftungsgrundlage liegt vor dem Ausscheiden" (a.priorAssessmentAt < k.departureTime)),
    a.exposure.at m a.priorAssessmentAt,
    fact s "Genau diese konkret bestätigte persönliche Verbindlichkeit betrifft im geprüften Ausschnitt weiterhin dieselbe ausgeschiedene Person"
      a.debtStillPersonallyConcernsThisFormerPartner]

structure ReleaseReview where
  account : AccountKey
  departure : Review
  contract : Terms
  liability : LiabilityAtExit
  party : SettlementParty := .unknown
  deriving Repr

def ReleaseReview.duty (n : ReleaseReview) (m : Matter) : Guard :=
  .all [n.liability.bound n.account n.departure m,n.contract.usesStatute n.account .release releaseSource,
    n.party.assigned n.account n.departure m .severance n.liability.exposure.debt.key.subject releaseSource]

structure MaturityAtReview where
  claim : PartnershipPartnerLiability.ClaimKey
  personallyLiable : String
  atTime : Tick
  legallyNotYetDue : Evidence := .unknown
  deriving Repr

def MaturityAtReview.unmatured (a : MaturityAtReview) (r : ReleaseReview) (m : Matter) : Guard :=
  if a.claim != r.liability.exposure.debt.key || a.personallyLiable != r.account.membership.member ||
      a.atTime != m.asOf then
    gap securitySource "Fälligkeitsprüfung betrifft dieselbe Schuld und Person und den konkret beurteilten Zeitpunkt"
  else fact securitySource "Konkrete Gesellschaftsverbindlichkeit ist im betrachteten Zeitpunkt rechtlich noch nicht fällig"
    a.legallyNotYetDue

inductive SecurityKind where
  | deposit | pledgedAsset | guarantee | otherwise (kind : String)
  deriving Repr

structure GivenSecurity where
  account : AccountKey
  claim : PartnershipPartnerLiability.ClaimKey
  given : Occurrence
  kind : SecurityKind
  providedBy : String
  legallySufficientForThisPersonalExposure : Evidence := .unknown
  givenWhileThisDebtNotYetDue : Evidence := .unknown
  deriving Repr

def ReleaseReview.mayProvideSecurity (r : ReleaseReview) (m : Matter) (when : MaturityAtReview) : Guard :=
  .all [r.duty m,when.unmatured r m]

def GivenSecurity.provided (e : GivenSecurity) (r : ReleaseReview) (m : Matter) : Guard :=
  .all [r.duty m,
    .check "Sicherheitsleistung bezeichnet genau den ehemaligen Gesellschafter und die konkret geschuldete Leistung"
      (e.account == r.account && e.claim == r.liability.exposure.debt.key && !e.given.name.isEmpty &&
        e.providedBy == r.party.name r.account),
    e.given.observed m.asOf "Die konkret zugeordnete Sicherheit wurde tatsächlich geleistet" [securitySource],
    (r.departure.candidateEnd m).elim (gap securitySource "Eintritt des Ausscheidens vor Leistung der Sicherheit") fun exited =>
      ordered securitySource "Sicherheit für den Ausgeschiedenen wurde nach dem Austritt geleistet" exited e.given .unknown,
    chronology securitySource [r.liability.exposure.debt.created,e.given],
    (match e.kind with
     | .otherwise name => .check "Eigene rechtlich verifizierte Sicherheitsform ist bezeichnet" !name.isEmpty
     | _ => .top),
    fact securitySource "Diese konkrete Sicherheit ist für den untersuchten Umfang tatsächlich und rechtlich ausreichend"
      e.legallySufficientForThisPersonalExposure,
    fact securitySource "Gerade diese Verbindlichkeit war bei der tatsächlichen Sicherheitsleistung noch nicht fällig"
      e.givenWhileThisDebtNotYetDue]

structure ValuationKey where
  account : AccountKey
  interest : String
  valuationTime : Tick
  deriving BEq, Repr

inductive ValuedInterest where
  | established (determination : String) (amount : Amount)
      (exactInterestValuedWithoutNecessaryEstimate : Evidence)
  | estimate (determination : String) (amount : Amount) (estimateNeeded : Evidence)
      (allocatedMethodAppliesToThisPreciseShare : Evidence)
  | unknown | disputed
  deriving Repr

structure Valuation where
  key : ValuationKey
  valuationOfExactInterestAndDate : Evidence := .unknown
  method : ValuedInterest
  deriving Repr

def Valuation.bound (v : Valuation) (k : AccountKey) : Guard := .all [
  .check "Bewertung betrifft genau den Anteil der bei diesem Ausscheiden endenden Mitgliedschaft zum erfassten rechtlich maßgeblichen Datum"
    (v.key.account == k && !v.key.interest.isEmpty && v.key.valuationTime == k.departureTime),
  fact valuationSource "Bewertungsstichtag und bewerteter Anteil sind für dieses Ausscheiden rechtlich festgestellt"
    v.valuationOfExactInterestAndDate]

def Valuation.estimateUsed (v : Valuation) : Guard :=
  match v.method with
  | .estimate id amount needed method => .all [
    .check "Schätzung bezeichnet den konkreten Ermittlungsvorgang und eine einheitliche Rechnungseinheit"
      (!id.isEmpty && !amount.currency.isEmpty),
    fact valuationSource "Eine Schätzung dieses konkret bezeichneten Anteilswerts ist erforderlich" needed,
    fact valuationSource "Die bezeichnete Schätzung betrifft gerade den Wert dieses Anteils nach einer hier tatsächlich gewählten, rechtlich geeigneten Methode"
      method]
  | .established _ _ e => .deny (fact valuationSource "Der Wert dieses Anteils ist ohne erforderliche Schätzung konkret festgestellt" e)
  | .unknown => gap valuationSource "Schätzbedürftigkeit und gegebenenfalls geeigneter Schätzungsvorgang"
  | .disputed => fact valuationSource "Die hier erforderliche Wertermittlung ist streitig" .disputed

def Valuation.withValue (v : Valuation) (k : AccountKey) (next : Amount → Guard) : Guard :=
  .all [v.bound k,
    match v.method with
    | .established id a e => .all [
      .check "Rechtlich feststehender Wert ist in einer konkreten Rechnungseinheit und durch eine bezeichnete Bewertung belegt"
        (!id.isEmpty && !a.currency.isEmpty),
      fact valuationSource "Für diesen konkret abgegrenzten Anteil ist keine zusätzliche Schätzung erforderlich" e,
      next a]
    | .estimate _ a .. => .all [v.estimateUsed,next a]
    | .unknown => gap valuationSource "Rechtlich maßgeblicher Wert des bezeichneten Anteils"
    | .disputed => fact valuationSource "Belegter Wert für diesen Anteil ist streitig" .disputed]

structure CompensationReview where
  account : AccountKey
  departure : Review
  contract : Terms
  valuation : Valuation
  adequateForThisSpecificValue : Evidence := .unknown
  party : SettlementParty := .unknown
  deriving Repr

def CompensationReview.statutoryBasis (r : CompensationReview) (m : Matter) : Guard :=
  .all [r.contract.usesStatute r.account .compensation paymentSource,
    r.party.assigned r.account r.departure m .severance r.valuation.key.interest paymentSource]

def CompensationReview.payable (r : CompensationReview) (m : Matter) : Guard :=
  .all [r.statutoryBasis m,r.valuation.withValue r.account fun q => .all [
    .check "Der konkret bemessene angemessene Ausgleich führt zu einer positiven Geldleistung" (q.units > 0),
    fact paymentSource "Dieser Wert ist als der für den konkret geprüften Fall angemessene Abfindungsbetrag rechtlich festgestellt"
      r.adequateForThisSpecificValue]]

def CompensationReview.amount (r : CompensationReview) (m : Matter) : Option Amount :=
  if (r.payable m).established then
    match r.valuation.method with
    | .established _ a _ | .estimate _ a .. => some a
    | _ => none
  else none

structure BalanceEntry where
  account : AccountKey
  legalPosition : String
  value : Datum Amount
  atTime : Tick
  legallyBelongsToThisSideOfThisLedger : Evidence := .unknown
  deriving Repr

structure ExitBalance where
  account : AccountKey
  balanceAt : Tick
  currency : String
  existingAssets : List BalanceEntry
  existingLiabilities : List BalanceEntry
  completeAssetAndLiabilityScopes : Evidence := .unknown
  deriving Repr

def BalanceEntry.confirmed (a : BalanceEntry) (b : ExitBalance) : Guard :=
  .all [
    .check "Einzelposition ist genau diesem Rechtsträger, der Ausscheidensakte und dem geprüften Bewertungszeitpunkt zugeordnet"
      (a.account == b.account && a.atTime == b.balanceAt && !a.legalPosition.isEmpty),
    fact deficitSource "Diese einzelne Position ist rechtlich gerade der geprüften Aktiv- oder Passivseite zugeordnet"
      a.legallyBelongsToThisSideOfThisLedger,
    a.value.checked "Feststehender Betrag dieser konkret zugeordneten Position" [deficitSource] fun amount =>
      .check "Wert der einzelnen Position ist nicht negativ und in derselben Rechnungseinheit bestimmt"
        (amount.units ≥ 0 && amount.currency == b.currency)]

def ExitBalance.qualified (b : ExitBalance) (k : AccountKey) : Guard :=
  let ids := (b.existingAssets ++ b.existingLiabilities).map (·.legalPosition)
  .all [
    .check "Vermögens- und Schuldenrechnung erfasst genau das bezeichnete Ausscheiden und den rechtlichen Stichtag"
      (b.account == k && b.balanceAt == k.departureTime && !b.currency.isEmpty),
    (if ids.eraseDups.length == ids.length then .top else
      fact deficitSource "Eine eindeutig bezeichnete konkrete Vermögens- oder Schuldenposition ist mehrfach erfasst" .disputed),
    fact deficitSource "Bewertete Vermögens- und Verbindlichkeitssummen sind rechtlich vollständig, einschließlich gegebenenfalls anzusetzender Abfindung"
      b.completeAssetAndLiabilityScopes,
    .all ((b.existingAssets ++ b.existingLiabilities).map (·.confirmed b))]

def ExitBalance.total (events : List BalanceEntry) : Rat :=
  (events.filterMap fun x => x.value.value?.map (·.units)).foldl (· + ·) 0

def ExitBalance.deficit (b : ExitBalance) : Rat := ExitBalance.total b.existingLiabilities - ExitBalance.total b.existingAssets

inductive LossAllocation where
  | calculatedUnder709 (account : AccountKey) (assessment : QuotaReview)
  | otherwiseLegallyEstablished (account : AccountKey) (clause : String) (share : Rat)
      (actualLossShareInThisSettlement : Evidence)
  | unknown | disputed
  deriving Repr

structure DeficitReview where
  account : AccountKey
  departure : Review
  contract : Terms
  balance : ExitBalance
  lossQuota : LossAllocation
  party : SettlementParty := .unknown
  deriving Repr

def DeficitReview.withQuota (r : DeficitReview) (m : Matter) (next : Rat → Guard) : Guard :=
  let s := deficitSource
  let apply := fun q => Guard.all [
    .check "Maßgeblicher Verlustanteil liegt zwischen null und eins" (0 ≤ q && q ≤ 1),next q]
  match r.lossQuota with
  | .calculatedUnder709 a q => .all [
    .check "Gesetzliche Verlustquote erfasst diesen ausgeschiedenen Gesellschafter unmittelbar vor der beurteilten Änderung"
      (a == r.account && q.issue == .loss && q.atTime == a.departureTime),
    q.withStatutoryQuota m.company a.membership.member apply]
  | .otherwiseLegallyEstablished a basis q known => .all [
    .check "Gesondert geprüfte Verlustquote betrifft dieselbe Mitgliedschaft und ist rechtlich begründet" (a == r.account && !basis.isEmpty),
    fact s "Vorgegebene Quote ist der rechtlich für diese Fehlbetragsbeteiligung geltende Gewinn- und Verlustanteil" known,
    apply q]
  | .unknown => gap s "Die für diese Mitgliedschaft maßgebliche Verlustquote ist bestimmt"
  | .disputed => fact s "Maßgebliche Verlustquote ist streitig" .disputed

def DeficitReview.withDebt (r : DeficitReview) (m : Matter) (next : Amount → Guard) : Guard :=
  let eligible := Guard.all [
    r.party.assigned r.account r.departure m .deficit "bewerteter Fehlbetrag" deficitSource,
    r.contract.usesStatute r.account .deficit deficitSource,
    r.balance.qualified r.account]
  if !eligible.established then eligible
  else .all [eligible,
    .check "Die beurteilten Verbindlichkeiten übersteigen das konkret festgestellte Gesellschaftsvermögen"
      (r.balance.deficit > 0),
    r.withQuota m fun share => .all [
      .check "Der ausgeschiedene Gesellschafter hat einen positiven Anteil am konkret nachgewiesenen Fehlbetrag" (share > 0),
      next ⟨r.balance.deficit * share,r.balance.currency⟩]]

def DeficitReview.obligation (r : DeficitReview) (m : Matter) : Guard := r.withDebt m (fun _ => .top)

private def publish (id : String) (sources : List String) (subject detail : String) (g : Guard)
    (atTime : Tick) : Branch String :=
  ⟨id,sources,subject,detail,g,if g.established then some atTime else none⟩

def ReleaseReview.finding (r : ReleaseReview) (m : Matter) : Branch String :=
  publish "728-company-owes-release-from-that-exact-personal-liability" (r.party.sources releaseSource)
    (r.account.membership.subject ++ " · " ++ r.liability.exposure.debt.key.subject)
    (s!"{r.party.name r.account} schuldet dem konkret Ausgeschiedenen die Befreiung von der zugeordneten persönlichen Haftung dem Grunde nach.")
    (r.duty m) r.account.departureTime

def ReleaseReview.securityFinding (r : ReleaseReview) (m : Matter) (when : MaturityAtReview) : Branch String :=
  publish "728-company-can-offer-security-for-identified-unmatured-debt" (r.party.sources securitySource)
    (r.account.membership.subject ++ " · " ++ r.liability.exposure.debt.key.subject)
    (s!"{r.party.name r.account} darf wegen dieser konkret noch nicht fälligen Schuld dem ehemaligen Gesellschafter Sicherheit anstelle der Befreiung leisten.")
    (r.mayProvideSecurity m when) m.asOf

def GivenSecurity.finding (e : GivenSecurity) (r : ReleaseReview) (m : Matter) : Branch String :=
  publish "728-company-actually-performed-security-option" (r.party.sources securitySource) e.account.membership.subject
    (s!"{e.providedBy} hat wegen dieser konkret zugeordneten Schuld gegenüber dem ehemaligen Gesellschafter rechtlich ausreichende Sicherheit geleistet.")
    (e.provided r m) e.given.atTime

def CompensationReview.findings (c : CompensationReview) (m : Matter) : List (Branch String) := [
  publish "728-former-partner-compensation-statutory-basis" (c.party.sources paymentSource) c.account.membership.subject
    (s!"Die konkret ausgeschiedene Person hat dem Grunde nach ein Abfindungsrecht gegen {c.party.name c.account}.")
    (c.statutoryBasis m) c.account.departureTime,
  publish "728-concrete-compensation-payable" (c.party.sources paymentSource) c.account.membership.subject
    (match c.amount m with
     | some a => s!"Die konkret beurteilte angemessene Abfindung beträgt {a.units} {a.currency}."
     | none => "Die Höhe eines positiven Abfindungsbetrags bleibt gesondert zu beurteilen.")
    (c.payable m) c.account.departureTime,
  publish "728-necessary-estimation-values-the-pertinent-share" (c.party.sources valuationSource) c.account.membership.subject
    "Für den bezeichneten Anteil wurde eine rechtlich erforderliche und geeignete Schätzung herangezogen."
    (.all [c.account.matches c.departure m,c.valuation.bound c.account,c.valuation.estimateUsed]) c.account.departureTime]

def DeficitReview.finding (d : DeficitReview) (m : Matter) : Branch String :=
  let result := d.withDebt m (fun amount =>
    .atom ⟨s!"Berechneter konkreter Fehlbetragsanteil: {amount.units} {amount.currency}",.yes,.comparison,[deficitSource]⟩)
  publish "728a-company-can-claim-this-individual-share-of-its-asset-deficit" (d.party.sources deficitSource)
    d.account.membership.subject
    (s!"Der ausgeschiedene Gesellschafter schuldet {d.party.name d.account} den konkret errechneten Anteil am nachgewiesenen Fehlbetrag.")
    result d.account.departureTime

end GermanLegalLean.BGB.PartnershipExitAccounting
