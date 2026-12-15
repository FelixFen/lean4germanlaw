import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.HGB.LimitedPartnership

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment)

abbrev Day := BGB.Deadlines.Date

/-! ### Quellen -/

abbrev purposeSource := "hgb.161.1.1.trade-under-common-firm"
abbrev limitedSource := "hgb.161.1.1.limited-partners-with-liability-sum"
abbrev generalSource := "hgb.161.1.1.general-partners-without-limit"
abbrev ohgRulesSource := "hgb.161.2.1.ohg-rules-apply-by-analogy"
abbrev filingSource := "hgb.162.1.1.filing-names-limited-partners-and-sums"
abbrev filingChangeSource := "hgb.162.2.1.entry-and-exit-follow-the-filing-rule"
abbrev dispositiveSource := "hgb.163.1.statutory-rules-yield-to-contract"
abbrev managementSource := "hgb.164.1.limited-partners-excluded-from-management"
abbrev extraordinarySource := "hgb.164.1.extraordinary-acts-need-all-partners"
abbrev banSource := "hgb.165.1.no-statutory-competition-ban"
abbrev remedySource := "hgb.165.1.no-competition-remedies"
abbrev copySource := "hgb.166.1.1.copy-of-annual-accounts"
abbrev inspectionSource := "hgb.166.1.1.inspection-of-supporting-records"
abbrev informationSource := "hgb.166.1.2.information-where-necessary"
abbrev clauseSource := "hgb.166.2.1.contrary-clause-void"
abbrev shortfallSource := "hgb.167.1.no-shortfall-share-for-paid-contribution"
abbrev payoutSource := "hgb.169.1.1.payout-limited-by-capital-account"
abbrev repaySource := "hgb.169.2.1.no-repayment-for-later-losses"
abbrev powerSource := "hgb.170.1.1.no-power-of-representation"
abbrev unitSource := "hgb.170.2.1.unit-partnership-shareholder-rights"
abbrev directSource := "hgb.171.1.1.direct-liability-up-to-liability-sum"
abbrev exclusionSource := "hgb.171.1.1.excluded-to-extent-contribution-paid"
abbrev administratorSource := "hgb.171.2.1.insolvency-administrator-exercises"
abbrev registerSource := "hgb.172.1.1.registered-amount-decides"
abbrev increaseSource := "hgb.172.2.1.unregistered-increase-needs-publicity"
abbrev waiverSource := "hgb.172.3.1.waiver-or-deferral-void-to-creditors"
abbrev repaidSource := "hgb.172.4.1.repaid-contribution-deemed-unpaid"
abbrev withdrawalSource := "hgb.172.4.2.profit-withdrawal-below-liability-sum"
abbrev adjustedSource := "hgb.172.4.3.unrealised-amounts-excluded-from-capital"
abbrev sharesSource := "hgb.172.5.1.contribution-in-gp-shares-deemed-unpaid"
abbrev sharesExceptionSource := "hgb.172.5.2.exception-for-partnership-with-natural-person-gp"
abbrev entrantSource := "hgb.173.1.1.entrant-liable-for-prior-obligations"
abbrev entrantAgreementSource := "hgb.173.2.1.contrary-agreement-void-to-third-parties"
abbrev reductionSource := "hgb.174.1.reduction-ineffective-until-registered"
abbrev earlierSource := "hgb.174.1.earlier-creditors-need-not-accept"
abbrev changeFilingSource := "hgb.175.1.all-partners-file-the-change"
abbrev foundingLiabilitySource := "hgb.176.1.1.unlimited-liability-before-registration"
abbrev entryLiabilitySource := "hgb.176.2.1.entrant-before-registration"
abbrev deathSource := "hgb.177.1.continued-with-heirs"
abbrev letterSource := "hgb.177a.1.business-letter-rules-apply"
abbrev letterPartnersSource := "hgb.177a.2.partner-data-only-for-general-partners"
abbrev liquidatorSource := "hgb.178.1.limited-partners-not-liquidators"
abbrev kgOpenedSource := "hgb.179.1.kg-insolvency-opened"
abbrev kgApplicationSource := "hgb.179.1.opening-conditions-and-filing"
abbrev rejectionSource := "hgb.179.2.rejection-for-lack-of-assets"

private def branch (subject : String) (t : Option Tick) (id : String) (sources : List String) (outcome : String)
    (g : Guard) : Branch String :=
  ⟨id, sources, subject, outcome, g, if g.established then t else none⟩

private def before (a b : Day) : Bool := compare a b == .lt
private def notAfter (a b : Day) : Bool := compare a b != .gt

/-- Gemeinsame Eingaben jeder Prüfung. -/
structure Ctx where
  name : String
  atTime : Moment
  pinnedVersionApplies : Evidence := .unknown
  /-- Der Gesellschaftsvertrag enthält eine abweichende Bestimmung (§ 163). -/
  contractDeviates : Evidence := .unknown
  deriving Repr

def Ctx.base (c : Ctx) (source : String) : Guard := .all [
  .check "Der Gegenstand der Prüfung ist bezeichnet" (!c.name.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" c.pinnedVersionApplies [source]]

/-- Vorschriften der §§ 164 bis 169 gelten nur, soweit der Gesellschaftsvertrag nichts anderes bestimmt. -/
def Ctx.inner (c : Ctx) (source : String) : Guard := .all [
  c.base source,
  .deny (.fact "Der Gesellschaftsvertrag enthält eine abweichende Bestimmung" c.contractDeviates [source])]

private def lim (e : Evidence) (source : String) : Guard :=
  .fact "Die Person ist Kommanditist der Gesellschaft" e [source]

inductive PartnerKind where
  | natural | corporation | partnershipWithNatural | partnershipWithoutNatural
  deriving BEq, DecidableEq, Repr

/-- Gesellschafter; eine Haftsumme kennzeichnet den Kommanditisten. -/
structure Partner where
  name : String
  kind : PartnerKind := .natural
  haftsumme : Option Nat := none
  deriving Repr

def Partner.limited (p : Partner) : Bool := p.haftsumme.isSome
def limitedOf (l : List Partner) : List Partner := l.filter fun p => p.limited
def generalOf (l : List Partner) : List Partner := l.filter fun p => !p.limited

/-! ### § 161: Begriff -/

structure Formation extends Ctx where
  tradeUnderFirm : Evidence := .unknown
  partners : List Partner
  ohgRuleExists : Evidence := .unknown
  sectionDeviates : Evidence := .unknown
  deriving Repr

def Formation.purpose (a : Formation) : Guard := .all [
  a.base purposeSource,
  .fact "Der Zweck ist auf den Betrieb eines Handelsgewerbes unter gemeinschaftlicher Firma gerichtet" a.tradeUnderFirm [purposeSource]]

def Formation.limited (a : Formation) : Guard := .all [
  a.base limitedSource,
  .check "Bei mindestens einem Gesellschafter ist die Haftung auf einen bestimmten Betrag (Haftsumme) beschränkt"
    (!(limitedOf a.partners).isEmpty),
  .check "Jede Haftsumme ist ein positiver Betrag" ((limitedOf a.partners).all fun p => 0 < p.haftsumme.getD 0)]

def Formation.general (a : Formation) : Guard := .all [
  a.base generalSource,
  .check "Bei mindestens einem Gesellschafter findet keine Haftungsbeschränkung statt" (!(generalOf a.partners).isEmpty)]

def Formation.kg (a : Formation) : Guard := .all [a.purpose, a.limited, a.general]

def Formation.ohgRules (a : Formation) : Guard := .all [
  a.kg,
  .fact "Eine Vorschrift für die offene Handelsgesellschaft passt auf den Fall" a.ohgRuleExists [ohgRulesSource],
  .deny (.fact "Der Abschnitt über die Kommanditgesellschaft schreibt etwas anderes vor" a.sectionDeviates [ohgRulesSource])]

def Formation.findings (a : Formation) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "purpose" [purposeSource] "Der Zweck ist ein Handelsgewerbe unter gemeinschaftlicher Firma" a.purpose,
   b "limited" [limitedSource] "Bei einem Teil der Gesellschafter ist die Haftung auf eine Haftsumme beschränkt" a.limited,
   b "general" [generalSource] "Beim anderen Teil der Gesellschafter findet keine Haftungsbeschränkung statt" a.general,
   b "kg" [purposeSource, limitedSource, generalSource] "Die Gesellschaft ist eine Kommanditgesellschaft" a.kg,
   b "ohg-rules" [ohgRulesSource] "Die Vorschriften der offenen Handelsgesellschaft sind entsprechend anzuwenden" a.ohgRules]

/-! ### § 162: Anmeldung -/

inductive FilingKind where
  | founding | entry | exit
  deriving BEq, DecidableEq, Repr

structure Filing extends Ctx where
  kind : FilingKind
  partners : List Partner
  /-- Eintretender oder ausscheidender Kommanditist mit Haftsumme. -/
  affected : Option (String × Nat) := none
  filed : List (String × Nat)
  /-- Die Angaben nach § 106 Absatz 2 sind vollständig. -/
  baseDataComplete : Evidence := .unknown
  deriving Repr

def Filing.listed (a : Filing) (n : String) (h : Nat) : Bool := a.filed.any fun (m, k) => m == n && k == h

def Filing.founding (a : Filing) : Guard := .all [
  a.base filingSource,
  .check "Es wird die Gesellschaft angemeldet" (a.kind == .founding),
  .fact "Die Angaben nach § 106 Absatz 2 sind enthalten" a.baseDataComplete [filingSource],
  .check "Es gibt mindestens einen Kommanditisten" (!(limitedOf a.partners).isEmpty),
  .check "Jeder Kommanditist ist mit der Haftsumme bezeichnet"
    ((limitedOf a.partners).all fun p => a.listed p.name (p.haftsumme.getD 0))]

def Filing.change (a : Filing) : Guard := .all [
  a.base filingChangeSource,
  .check "Es wird ein Eintritt oder ein Ausscheiden angemeldet" (a.kind != .founding),
  .fact "Die Angaben nach § 106 Absatz 2 sind enthalten" a.baseDataComplete [filingChangeSource],
  match a.affected with
  | some (n, h) =>
    .all [.check "Der betroffene Kommanditist ist mit der Haftsumme bezeichnet" (a.listed n h),
          .check "Ein eintretender Kommanditist gehört mit dieser Haftsumme zu den Gesellschaftern"
            (a.kind != .entry || (limitedOf a.partners).any fun p => p.name == n && p.haftsumme == some h)]
  | none => .check "Der betroffene Kommanditist ist bezeichnet" false]

def Filing.findings (a : Filing) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "founding" [filingSource] "Die Anmeldung enthält die Kommanditisten und die Haftsumme eines jeden" a.founding,
   b "change" [filingChangeSource] "Eintritt und Ausscheiden eines Kommanditisten werden mit Haftsumme angemeldet" a.change]

/-! ### § 163: abweichende Bestimmungen -/

structure Dispositive extends Ctx where
  internal : Evidence := .unknown
  deriving Repr

def Dispositive.defaults (a : Dispositive) : Guard := .all [
  a.inner dispositiveSource,
  .fact "Es geht um das Verhältnis der Gesellschafter untereinander" a.internal [dispositiveSource]]

def Dispositive.findings (a : Dispositive) : List (Branch String) :=
  [branch a.name a.atTime.tick? "defaults" [dispositiveSource]
    "Die besonderen Vorschriften der §§ 164 bis 169 gelten mangels abweichender Bestimmung" a.defaults]

/-! ### § 164: Geschäftsführung -/

inductive ActKind where
  | ordinary | extraordinary
  deriving BEq, DecidableEq, Repr

structure Management extends Ctx where
  limitedPartner : Evidence := .unknown
  act : ActKind
  partners : List String
  resolved : List String := []
  deriving Repr

def Management.excluded (a : Management) : Guard := .all [
  a.inner managementSource, lim a.limitedPartner managementSource]

def Management.resolution (a : Management) : Guard := .all [
  a.inner extraordinarySource,
  .check "Das Geschäft geht über den gewöhnlichen Betrieb des Handelsgewerbes hinaus" (a.act == .extraordinary),
  .check "Alle Gesellschafter einschließlich der Kommanditisten haben beschlossen"
    (!a.partners.isEmpty && a.partners.all fun p => a.resolved.contains p)]

def Management.findings (a : Management) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "excluded" [managementSource] "Der Kommanditist ist von der Geschäftsführungsbefugnis ausgeschlossen" a.excluded,
   b "resolution" [extraordinarySource] "Das außergewöhnliche Geschäft ist durch Beschluss aller Gesellschafter gedeckt" a.resolution]

/-! ### § 165: Wettbewerb -/

inductive Activity where
  | noActivity | sameTrade | similarAsGeneralPartner
  deriving BEq, DecidableEq, Repr

structure Competition extends Ctx where
  limitedPartner : Evidence := .unknown
  activity : Activity
  claimUnder118 : Evidence := .unknown
  deriving Repr

def Competition.free (a : Competition) : Guard := .all [
  a.inner banSource, lim a.limitedPartner banSource,
  .check "Der Kommanditist macht Geschäfte im Handelszweig oder nimmt an einer gleichartigen Gesellschaft als persönlich haftender Gesellschafter teil"
    (a.activity != .noActivity)]

def Competition.noRemedy (a : Competition) : Guard := .all [
  a.inner remedySource, lim a.limitedPartner remedySource,
  .check "Der Kommanditist betätigt sich im Wettbewerb" (a.activity != .noActivity),
  .fact "Die Gesellschaft stützt einen Anspruch auf § 118" a.claimUnder118 [remedySource]]

def Competition.findings (a : Competition) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "free" [banSource] "Das gesetzliche Wettbewerbsverbot gilt für den Kommanditisten nicht" a.free,
   b "no-remedy" [remedySource] "Die Ansprüche nach § 118 stehen der Gesellschaft gegen den Kommanditisten nicht zu" a.noRemedy]

/-! ### § 166: Informationsrecht -/

inductive ClauseEffect where
  | noClause | excludes | restricts | extends
  deriving BEq, DecidableEq, Repr

structure Information extends Ctx where
  limitedPartner : Evidence := .unknown
  accountsExist : Evidence := .unknown
  copyRequested : Evidence := .unknown
  inspectionRequested : Evidence := .unknown
  inspectionForReview : Evidence := .unknown
  informationRequested : Evidence := .unknown
  necessary : Evidence := .unknown
  suspicion : Evidence := .unknown
  clause : ClauseEffect := .noClause
  deriving Repr

def Information.copy (a : Information) : Guard := .all [
  a.base copySource, lim a.limitedPartner copySource,
  .fact "Ein Jahresabschluss ist aufgestellt" a.accountsExist [copySource],
  .fact "Der Kommanditist verlangt eine Abschrift" a.copyRequested [copySource]]

def Information.inspection (a : Information) : Guard := .all [
  a.base inspectionSource, lim a.limitedPartner inspectionSource,
  .fact "Ein Jahresabschluss ist aufgestellt" a.accountsExist [inspectionSource],
  .fact "Der Kommanditist verlangt Einsicht in die Geschäftsunterlagen" a.inspectionRequested [inspectionSource],
  .fact "Die Einsicht dient der Überprüfung des Jahresabschlusses" a.inspectionForReview [inspectionSource]]

/-- Ein Grund zur Annahme unredlicher Geschäftsführung gilt als Fall der Erforderlichkeit. -/
def Information.information (a : Information) : Guard := .all [
  a.base informationSource, lim a.limitedPartner informationSource,
  .fact "Der Kommanditist verlangt Auskunft über Gesellschaftsangelegenheiten" a.informationRequested [informationSource],
  .any [.fact "Die Auskunft ist zur Wahrnehmung der Mitgliedschaftsrechte erforderlich" a.necessary [informationSource],
        .fact "Es besteht Grund zur Annahme unredlicher Geschäftsführung" a.suspicion [informationSource]]]

def Information.clauseVoid (a : Information) : Guard := .all [
  a.base clauseSource, lim a.limitedPartner clauseSource,
  .check "Die Vereinbarung schließt die Rechte aus oder beschränkt sie zuwider" (a.clause == .excludes || a.clause == .restricts)]

def Information.findings (a : Information) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "copy" [copySource] "Der Kommanditist kann eine Abschrift des Jahresabschlusses verlangen" a.copy,
   b "inspection" [inspectionSource] "Der Kommanditist kann zur Überprüfung Einsicht in die Geschäftsunterlagen nehmen" a.inspection,
   b "information" [informationSource] "Der Kommanditist kann Auskunft über die Gesellschaftsangelegenheiten verlangen" a.information,
   b "clause-void" [clauseSource] "Die Vereinbarung über den Ausschluss oder die Beschränkung der Rechte ist unwirksam" a.clauseVoid]

/-! ### § 167: Verlustbeteiligung -/

structure Shortfall extends Ctx where
  limitedPartner : Evidence := .unknown
  agreed : Nat
  paid : Nat
  shortfall : Nat
  shareNum : Nat := 1
  shareDen : Nat := 1
  /-- Betrag, den die Gesellschaft nach den §§ 136 und 149 verlangt. -/
  claimed : Nat := 0
  deriving Repr

def Shortfall.share (a : Shortfall) : Nat := if a.shareDen == 0 then 0 else a.shortfall * a.shareNum / a.shareDen
def Shortfall.openContribution (a : Shortfall) : Nat := a.agreed - a.paid
def Shortfall.maxClaim (a : Shortfall) : Nat := min a.share a.openContribution

def Shortfall.exempt (a : Shortfall) : Guard := .all [
  a.inner shortfallSource, lim a.limitedPartner shortfallSource,
  .check "Eine Einlage ist vereinbart" (0 < a.agreed),
  .check "Die vereinbarte Einlage ist vollständig geleistet" (a.agreed ≤ a.paid),
  .check "Die §§ 136 und 149 werden gegen den Kommanditisten nicht geltend gemacht" (a.claimed == 0)]

def Shortfall.limit (a : Shortfall) : Guard := .all [
  a.inner shortfallSource, lim a.limitedPartner shortfallSource,
  .check "Das Verlustverhältnis hat einen Nenner" (0 < a.shareDen),
  .check "Verlangt wird höchstens der auf den offenen Einlagebetrag entfallende Teil des Fehlbetrags" (a.claimed ≤ a.maxClaim)]

def Shortfall.findings (a : Shortfall) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "exempt" [shortfallSource] "Die §§ 136 und 149 sind auf den Kommanditisten mit voll geleisteter Einlage nicht anzuwenden" a.exempt,
   b "limit" [shortfallSource] "Der Kommanditist trägt den Fehlbetrag nur, soweit die Einlage nicht geleistet ist" a.limit]

/-! ### § 169: Gewinn -/

structure Profit extends Ctx where
  limitedPartner : Evidence := .unknown
  /-- Auf die vereinbarte Einlage geleisteter Betrag. -/
  paidIn : Nat
  /-- Kapitalanteil vor der Auszahlung, nach zugewiesenen Verlusten, einschließlich des Gewinns. -/
  capital : Int
  profitShare : Nat
  demanded : Nat
  /-- Bereits bezogener Gewinn und Kapitalanteil zum Zeitpunkt der Auszahlung. -/
  paidOut : Nat := 0
  capitalAtPayout : Int := 0
  laterLoss : Nat := 0
  repaymentDemanded : Nat := 0
  lossReason : Evidence := .unknown
  deriving Repr

def Profit.maxPayout (a : Profit) : Nat := min a.profitShare (a.capital - a.paidIn).toNat

def Profit.claim (a : Profit) : Guard := .all [
  a.inner payoutSource, lim a.limitedPartner payoutSource,
  .check "Verlangt wird ein Gewinn im Rahmen des zugewiesenen Gewinnanteils" (0 < a.demanded && a.demanded ≤ a.profitShare),
  .check "Der Kapitalanteil ist nicht durch Verlust unter den geleisteten Betrag gemindert" (a.paidIn ≤ a.capital),
  .check "Der Kapitalanteil würde durch die Auszahlung nicht unter den geleisteten Betrag fallen"
    ((a.paidIn : Int) ≤ a.capital - a.demanded)]

def Profit.noRepayment (a : Profit) : Guard := .all [
  a.inner repaySource, lim a.limitedPartner repaySource,
  .check "Gewinn wurde bezogen" (0 < a.paidOut),
  .check "Der Gewinn wurde innerhalb der Grenze des Absatzes 1 bezogen" ((a.paidIn : Int) ≤ a.capitalAtPayout - a.paidOut),
  .check "Spätere Verluste sind eingetreten" (0 < a.laterLoss),
  .check "Die Rückzahlung wird verlangt" (0 < a.repaymentDemanded),
  .fact "Die Rückforderung wird auf die späteren Verluste gestützt" a.lossReason [repaySource]]

def Profit.findings (a : Profit) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "claim" [payoutSource] "Der Kommanditist kann die Auszahlung des Gewinns fordern" a.claim,
   b "no-repayment" [repaySource] "Der Kommanditist muss den bezogenen Gewinn wegen späterer Verluste nicht zurückzahlen" a.noRepayment]

/-! ### § 170: Vertretung -/

inductive Basis where
  | membership | proxy | procuration
  deriving BEq, DecidableEq, Repr

structure Representation extends Ctx where
  limitedPartner : Evidence := .unknown
  basis : Basis
  partners : List Partner := []
  companyHoldsPercent : Nat := 0
  exercisedBy : List String := []
  agreementOtherwise : Evidence := .unknown
  deriving Repr

def Representation.noPower (a : Representation) : Guard := .all [
  a.base powerSource, lim a.limitedPartner powerSource,
  .check "Die Befugnis wird aus der Stellung als Kommanditist hergeleitet" (a.basis == .membership)]

def Representation.unit (a : Representation) : Guard := .all [
  a.base unitSource,
  .check "Es gibt genau einen persönlich haftenden Gesellschafter" ((generalOf a.partners).length == 1),
  .check "Der einzige persönlich haftende Gesellschafter ist eine Kapitalgesellschaft"
    ((generalOf a.partners).all fun p => p.kind == .corporation),
  .check "Die Gesellschaft hält sämtliche Anteile an der Kapitalgesellschaft" (a.companyHoldsPercent == 100),
  .deny (.fact "Es besteht eine abweichende Vereinbarung" a.agreementOtherwise [unitSource]),
  .check "Die Rechte in der Gesellschafterversammlung nehmen die Kommanditisten wahr"
    (!a.exercisedBy.isEmpty && (a.exercisedBy.all fun n => (limitedOf a.partners).any fun p => p.name == n) &&
      ((limitedOf a.partners).all fun p => a.exercisedBy.contains p.name))]

def Representation.findings (a : Representation) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "no-power" [powerSource] "Der Kommanditist ist als solcher nicht befugt, die Gesellschaft zu vertreten" a.noPower,
   b "unit" [unitSource] "Die Kommanditisten nehmen die Rechte in der Gesellschafterversammlung der Kapitalgesellschaft wahr" a.unit]

/-! ### §§ 171 bis 173: Haftung der Kommanditisten -/

inductive Exerciser where
  | creditor | administrator | custodian
  deriving BEq, DecidableEq, Repr

structure Liability extends Ctx where
  limitedPartner : Evidence := .unknown
  contractSum : Nat
  registeredAmount : Option Nat := none
  registeredOn : Option Day := none
  appliedSum : Nat := 0
  published : Evidence := .unknown
  notified : Evidence := .unknown
  agreed : Nat
  paid : Nat := 0
  repaid : Nat := 0
  withdrawal : Nat := 0
  /-- Kapitalanteil vor der Entnahme, wie ausgewiesen. -/
  capitalReported : Int := 0
  /-- Beträge nach § 253 Absatz 6 Satz 2 und § 268 Absatz 8. -/
  excluded : Nat := 0
  capitalApplied : Int := 0
  waiverAgreed : Evidence := .unknown
  waived : Nat := 0
  inGpShares : Nat := 0
  generalPartners : List PartnerKind := []
  creditorClaim : Evidence := .unknown
  demanded : Nat := 0
  proceedingOpened : Option Day := none
  proceedingEnded : Option Day := none
  exerciser : Exerciser := .creditor
  entersAsLimited : Evidence := .unknown
  entryDay : Option Day := none
  obligationDay : Option Day := none
  agreementExcludes : Evidence := .unknown
  thirdParty : Evidence := .unknown
  deriving Repr

def Liability.registered (a : Liability) : Bool :=
  match a.registeredOn with
  | some d => notAfter d a.atTime.day
  | none => false

def Liability.publicity (a : Liability) : Bool := a.published == .yes || a.notified == .yes

/-- Haftsumme im Verhältnis zu den Gläubigern. -/
def Liability.sum (a : Liability) : Nat :=
  match a.registeredAmount with
  | some r => if a.registered then (if r < a.contractSum && a.publicity then a.contractSum else r) else a.contractSum
  | none => a.contractSum

def Liability.capitalAdjusted (a : Liability) : Int := a.capitalReported - a.excluded

/-- Der Teil der Entnahme, der den Kapitalanteil unter die Haftsumme mindert oder unterhalb davon erfolgt. -/
def Liability.revived (a : Liability) : Nat :=
  if a.withdrawal == 0 then 0 else min a.withdrawal ((a.sum : Int) - (a.capitalAdjusted - a.withdrawal)).toNat

def Liability.noNaturalGp (a : Liability) : Bool :=
  !a.generalPartners.isEmpty && a.generalPartners.all fun k => k != .natural

def Liability.exceptionGp (a : Liability) : Bool := a.generalPartners.any fun k => k == .partnershipWithNatural
def Liability.sharesUnpaid (a : Liability) : Nat := if a.noNaturalGp && !a.exceptionGp then a.inGpShares else 0

def Liability.creditedWith (a : Liability) (repaid : Nat) : Nat :=
  min (min (a.paid - (repaid + a.revived + a.sharesUnpaid)) a.agreed) a.sum

/-- Durch geleistete Einlage gedeckter Teil der Haftsumme. -/
def Liability.credited (a : Liability) : Nat := a.creditedWith a.repaid
def Liability.openAmount (a : Liability) : Nat := a.sum - a.credited

def Liability.inProceeding (a : Liability) : Bool :=
  match a.proceedingOpened with
  | some d => notAfter d a.atTime.day &&
      (match a.proceedingEnded with
       | some e => before a.atTime.day e
       | none => true)
  | none => false

def Liability.priorObligation (a : Liability) : Bool :=
  match a.entryDay, a.obligationDay with
  | some e, some o => before o e
  | _, _ => false

def Liability.claimBase (a : Liability) (source : String) : Guard := .all [
  a.base source, lim a.limitedPartner source,
  .fact "Eine Verbindlichkeit der Gesellschaft besteht" a.creditorClaim [source]]

def Liability.direct (a : Liability) : Guard := .all [
  a.claimBase directSource,
  .check "Die verlangte Haftung übersteigt die Haftsumme nicht" (0 < a.demanded && a.demanded ≤ a.sum)]

def Liability.exclusion (a : Liability) : Guard := .all [
  a.claimBase exclusionSource,
  .check "Verlangt wird höchstens der noch nicht durch die Einlage gedeckte Betrag" (0 < a.demanded && a.demanded ≤ a.openAmount)]

def Liability.administrator (a : Liability) : Guard := .all [
  a.base administratorSource, lim a.limitedPartner administratorSource,
  .check "Das Insolvenzverfahren über das Vermögen der Gesellschaft ist eröffnet und dauert an" a.inProceeding,
  .check "Das Recht übt der Insolvenzverwalter oder der Sachwalter aus" (a.exerciser == .administrator || a.exerciser == .custodian)]

def Liability.registerDecides (a : Liability) : Guard := .all [
  a.base registerSource, lim a.limitedPartner registerSource,
  .check "Die Eintragung im Handelsregister liegt vor" a.registered,
  .check "Zugrunde gelegt wird der eingetragene Betrag" (a.registeredAmount == some a.appliedSum)]

def Liability.increase (a : Liability) : Guard := .all [
  a.base increaseSource, lim a.limitedPartner increaseSource,
  .check "Die Haftsumme ist eingetragen und die vereinbarte Haftsumme liegt höher"
    (a.registered && (a.registeredAmount.getD 0) < a.contractSum),
  .any [.fact "Die Erhöhung ist handelsüblich kundgemacht" a.published [increaseSource],
        .fact "Die Erhöhung ist dem Gläubiger von der Gesellschaft mitgeteilt" a.notified [increaseSource]]]

def Liability.waiver (a : Liability) : Guard := .all [
  a.claimBase waiverSource,
  .fact "Die Einlage ist durch Vereinbarung der Gesellschafter erlassen oder gestundet" a.waiverAgreed [waiverSource],
  .check "Ein Betrag ist erlassen oder gestundet" (0 < a.waived),
  .check "Der erlassene oder gestundete Betrag bleibt im offenen Haftungsbetrag" (a.waived ≤ a.openAmount),
  .check "Verlangt wird höchstens der offene Haftungsbetrag" (0 < a.demanded && a.demanded ≤ a.openAmount)]

def Liability.repaidContribution (a : Liability) : Guard := .all [
  a.claimBase repaidSource,
  .check "Ein Teil der Einlage ist zurückbezahlt" (0 < a.repaid),
  .check "Die Haftung ist um den zurückbezahlten Betrag höher als ohne Rückzahlung" (a.creditedWith 0 > a.credited),
  .check "Verlangt wird höchstens der offene Haftungsbetrag" (0 < a.demanded && a.demanded ≤ a.openAmount)]

def Liability.withdrawalRevives (a : Liability) : Guard := .all [
  a.claimBase withdrawalSource,
  .check "Gewinnanteile sind entnommen" (0 < a.withdrawal),
  .check "Der Kapitalanteil ist unter die Haftsumme herabgemindert oder wird dadurch herabgemindert" (0 < a.revived),
  .check "Verlangt wird höchstens der offene Haftungsbetrag" (0 < a.demanded && a.demanded ≤ a.openAmount)]

def Liability.adjustedCapital (a : Liability) : Guard := .all [
  a.base adjustedSource, lim a.limitedPartner adjustedSource,
  .check "Es gibt Beträge im Sinne der §§ 253 Absatz 6 Satz 2 und 268 Absatz 8" (0 < a.excluded),
  .check "Der angesetzte Kapitalanteil ist um diese Beträge gekürzt" (a.capitalApplied == a.capitalAdjusted)]

def Liability.sharesGuard (a : Liability) (source : String) (exception : Bool) : Guard := .all [
  a.claimBase source,
  .check "Kein persönlich haftender Gesellschafter ist eine natürliche Person" a.noNaturalGp,
  .check "Die Einlage ist in Anteilen an den persönlich haftenden Gesellschaftern bewirkt" (0 < a.inGpShares),
  if exception then
    .all [.check "Zu den persönlich haftenden Gesellschaftern gehört eine offene Handelsgesellschaft oder Kommanditgesellschaft mit natürlicher Person als persönlich haftendem Gesellschafter" a.exceptionGp,
          .check "Die Einlage in Anteilen bleibt als geleistet angerechnet" (a.sharesUnpaid == 0)]
  else
    .all [.check "Zu den persönlich haftenden Gesellschaftern gehört keine solche Gesellschaft" (!a.exceptionGp),
          .check "Verlangt wird höchstens der offene Haftungsbetrag" (0 < a.demanded && a.demanded ≤ a.openAmount)]]

def Liability.entrant (a : Liability) : Guard := .all [
  a.claimBase entrantSource,
  .fact "Der Gesellschafter tritt als Kommanditist in eine bestehende Handelsgesellschaft ein" a.entersAsLimited [entrantSource],
  .check "Die Verbindlichkeit ist vor dem Eintritt begründet" a.priorObligation,
  .check "Verlangt wird höchstens der nach §§ 171 und 172 offene Haftungsbetrag" (0 < a.demanded && a.demanded ≤ a.openAmount)]

def Liability.entrantAgreement (a : Liability) : Guard := .all [
  a.base entrantAgreementSource, lim a.limitedPartner entrantAgreementSource,
  .fact "Eine Vereinbarung schließt die Haftung für Altverbindlichkeiten aus" a.agreementExcludes [entrantAgreementSource],
  .fact "Der Gläubiger ist nicht an der Vereinbarung beteiligt" a.thirdParty [entrantAgreementSource]]

def Liability.findings (a : Liability) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "direct" [directSource] "Der Kommanditist haftet den Gläubigern unmittelbar bis zur Höhe der Haftsumme" a.direct,
   b "exclusion" [exclusionSource] "Die Haftung ist ausgeschlossen, soweit die vereinbarte Einlage geleistet ist" a.exclusion,
   b "administrator" [administratorSource] "Der Insolvenzverwalter oder Sachwalter übt das Haftungsrecht der Gläubiger aus" a.administrator,
   b "register" [registerSource] "Die Haftsumme bestimmt sich nach dem eingetragenen Betrag" a.registerDecides,
   b "increase" [increaseSource] "Gläubiger können sich auf die nicht eingetragene Erhöhung berufen" a.increase,
   b "waiver" [waiverSource] "Erlass oder Stundung der Einlage ist den Gläubigern gegenüber unwirksam" a.waiver,
   b "repaid" [repaidSource] "Die zurückbezahlte Einlage gilt den Gläubigern gegenüber als nicht geleistet" a.repaidContribution,
   b "withdrawal" [withdrawalSource] "Die Entnahme unterhalb der Haftsumme lässt die Haftung wieder aufleben" a.withdrawalRevives,
   b "adjusted" [adjustedSource] "Der Kapitalanteil wird ohne die ausgenommenen Beträge berechnet" a.adjustedCapital,
   b "shares" [sharesSource] "Die Einlage in Anteilen an den persönlich haftenden Gesellschaftern gilt als nicht geleistet" (a.sharesGuard sharesSource false),
   b "shares-exception" [sharesExceptionSource] "Die Einlage in Anteilen an den persönlich haftenden Gesellschaftern bleibt geleistet" (a.sharesGuard sharesExceptionSource true),
   b "entrant" [entrantSource] "Der eintretende Kommanditist haftet für die vor seinem Eintritt begründeten Verbindlichkeiten" a.entrant,
   b "entrant-agreement" [entrantAgreementSource] "Die entgegenstehende Vereinbarung ist Dritten gegenüber unwirksam" a.entrantAgreement]

/-! ### §§ 174, 175: Herabsetzung der Haftsumme -/

structure Reduction extends Ctx where
  oldSum : Nat
  newSum : Nat
  enteredOn : Option Day := none
  courtIsSeat : Evidence := .unknown
  claimDay : Day
  deriving Repr

def Reduction.entered (a : Reduction) : Bool :=
  match a.enteredOn with
  | some d => notAfter d a.atTime.day
  | none => false

def Reduction.claimAtEntry (a : Reduction) : Bool :=
  match a.enteredOn with
  | some d => notAfter a.claimDay d
  | none => false

/-- Haftsumme, die der Gläubiger gegen sich gelten lassen muss. -/
def Reduction.applicable (a : Reduction) : Nat :=
  if a.entered && a.courtIsSeat == .yes && !a.claimAtEntry then a.newSum else a.oldSum

def Reduction.ineffective (a : Reduction) : Guard := .all [
  a.base reductionSource,
  .check "Die Haftsumme wird herabgesetzt" (a.newSum < a.oldSum),
  .any [.check "Die Herabsetzung ist nicht eingetragen" (!a.entered),
        .deny (.fact "Die Eintragung erfolgte beim Registergericht des Sitzes der Gesellschaft" a.courtIsSeat [reductionSource])]]

def Reduction.earlier (a : Reduction) : Guard := .all [
  a.base earlierSource,
  .check "Die Haftsumme wird herabgesetzt" (a.newSum < a.oldSum),
  .check "Die Herabsetzung ist eingetragen" a.entered,
  .fact "Die Eintragung erfolgte beim Registergericht des Sitzes der Gesellschaft" a.courtIsSeat [earlierSource],
  .check "Die Forderung war zur Zeit der Eintragung begründet" a.claimAtEntry]

structure Change extends Ctx where
  oldSum : Nat
  newSum : Nat
  partners : List String
  filedBy : List String
  deriving Repr

def Change.filing (a : Change) : Guard := .all [
  a.base changeFilingSource,
  .check "Die Haftsumme wird erhöht oder herabgesetzt" (a.oldSum != a.newSum),
  .check "Die Gesellschafter sind bezeichnet" (!a.partners.isEmpty),
  .check "Sämtliche Gesellschafter haben die Änderung angemeldet" (a.partners.all fun p => a.filedBy.contains p)]

def Reduction.findings (a : Reduction) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "ineffective" [reductionSource] "Die Herabsetzung ist den Gläubigern gegenüber unwirksam" a.ineffective,
   b "earlier" [earlierSource] "Gläubiger früherer Forderungen müssen die Herabsetzung nicht gegen sich gelten lassen" a.earlier]

def Change.findings (a : Change) : List (Branch String) :=
  [branch a.name a.atTime.tick? "filing" [changeFilingSource] "Sämtliche Gesellschafter haben die Änderung der Haftsumme angemeldet" a.filing]

/-! ### § 176: Haftung vor der Eintragung -/

inductive Entry where
  | founding | joining
  deriving BEq, DecidableEq, Repr

structure PreRegistration extends Ctx where
  mode : Entry
  tradeUnderFirm : Evidence := .unknown
  limitedPartner : Evidence := .unknown
  participationOn : Option Day := none
  entryOn : Option Day := none
  registeredOn : Option Day := none
  obligationOn : Day
  consent : Evidence := .unknown
  creditorKnew : Evidence := .unknown
  deriving Repr

def PreRegistration.beforeRegistration (a : PreRegistration) : Bool :=
  match a.registeredOn with
  | some r => before a.obligationOn r
  | none => true

def PreRegistration.founding (a : PreRegistration) : Guard := .all [
  a.base foundingLiabilitySource, lim a.limitedPartner foundingLiabilitySource,
  .check "Es geht um die Gesellschaft vor ihrer ersten Eintragung" (a.mode == .founding),
  .fact "Der Zweck ist ein Handelsgewerbe unter gemeinschaftlicher Firma" a.tradeUnderFirm [foundingLiabilitySource],
  .check "Die Gesellschaft hat vor der Eintragung am Rechtsverkehr teilgenommen und die Verbindlichkeit ist danach begründet"
    (match a.participationOn with
     | some p => notAfter p a.obligationOn && a.beforeRegistration
     | none => false),
  .fact "Der Kommanditist hat der Teilnahme am Rechtsverkehr zugestimmt" a.consent [foundingLiabilitySource],
  .deny (.fact "Die Beteiligung als Kommanditist war dem Gläubiger bekannt" a.creditorKnew [foundingLiabilitySource])]

def PreRegistration.joining (a : PreRegistration) : Guard := .all [
  a.base entryLiabilitySource, lim a.limitedPartner entryLiabilitySource,
  .check "Es tritt ein weiterer Gesellschafter als Kommanditist in eine bestehende Handelsgesellschaft ein" (a.mode == .joining),
  .check "Die Verbindlichkeit ist zwischen Eintritt und Eintragung des Eintritts begründet"
    (match a.entryOn with
     | some e => notAfter e a.obligationOn && a.beforeRegistration
     | none => false),
  .fact "Der Kommanditist hat der Teilnahme am Rechtsverkehr zugestimmt" a.consent [entryLiabilitySource],
  .deny (.fact "Die Beteiligung als Kommanditist war dem Gläubiger bekannt" a.creditorKnew [entryLiabilitySource])]

def PreRegistration.findings (a : PreRegistration) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "founding" [foundingLiabilitySource] "Der Kommanditist haftet für die bis zur Eintragung begründeten Verbindlichkeiten gleich einem persönlich haftenden Gesellschafter" a.founding,
   b "joining" [entryLiabilitySource] "Der eintretende Kommanditist haftet bis zur Eintragung seines Eintritts gleich einem persönlich haftenden Gesellschafter" a.joining]

/-! ### §§ 177 bis 179 -/

inductive DeathClause where
  | noClause | dissolution | exclusion
  deriving BEq, DecidableEq, Repr

structure Death extends Ctx where
  limitedPartner : Evidence := .unknown
  died : Evidence := .unknown
  heirsExist : Evidence := .unknown
  clause : DeathClause := .noClause
  deriving Repr

def Death.continued (a : Death) : Guard := .all [
  a.base deathSource, lim a.limitedPartner deathSource,
  .fact "Der Kommanditist ist gestorben" a.died [deathSource],
  .fact "Es gibt Erben" a.heirsExist [deathSource],
  .check "Eine abweichende vertragliche Bestimmung fehlt" (a.clause == .noClause)]

def Death.findings (a : Death) : List (Branch String) :=
  [branch a.name a.atTime.tick? "continued" [deathSource] "Die Gesellschaft wird mit den Erben des Kommanditisten fortgesetzt" a.continued]

structure Letter extends Ctx where
  kommanditistNatural : Evidence := .unknown
  partners : List Partner
  basicShown : List String
  partnerDataShown : List String
  deriving Repr

def requiredLetterData : List String := ["Firma", "Sitz", "Registergericht", "Registernummer"]

def Letter.noNaturalGp (a : Letter) : Bool :=
  !(generalOf a.partners).isEmpty && (generalOf a.partners).all fun p => p.kind != .natural

def Letter.basic (a : Letter) : Guard := .all [
  a.base letterSource,
  .fact "Ein Kommanditist ist eine natürliche Person" a.kommanditistNatural [letterSource],
  .check "Der Geschäftsbrief nennt Firma, Sitz, Registergericht und Registernummer" (requiredLetterData.all fun d => a.basicShown.contains d)]

/-- Die Angaben über die Gesellschafter werden verlangt, wenn kein persönlich haftender Gesellschafter eine natürliche Person ist. -/
def Letter.partnerData (a : Letter) : Guard := .all [
  a.base letterPartnersSource,
  .fact "Ein Kommanditist ist eine natürliche Person" a.kommanditistNatural [letterPartnersSource],
  .check "Kein persönlich haftender Gesellschafter ist eine natürliche Person" a.noNaturalGp,
  .check "Die Angaben stehen für alle persönlich haftenden Gesellschafter auf dem Geschäftsbrief"
    ((generalOf a.partners).all fun p => a.partnerDataShown.contains p.name)]

def Letter.findings (a : Letter) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "basic" [letterSource] "Der Geschäftsbrief enthält die Angaben nach § 125 Absatz 1 Satz 1" a.basic,
   b "partner-data" [letterPartnersSource] "Die Gesellschafterangaben sind für die persönlich haftenden Gesellschafter vollständig" a.partnerData]

structure Liquidation extends Ctx where
  partners : List Partner
  /-- Liquidatoren; wahr, wenn durch Vereinbarung oder Beschluss berufen. -/
  liquidators : List (String × Bool)
  deriving Repr

def Liquidation.guard (a : Liquidation) : Guard := .all [
  a.base liquidatorSource,
  .check "Es gibt mindestens einen Kommanditisten" (!(limitedOf a.partners).isEmpty),
  .check "Kein Kommanditist ist kraft Gesetzes Liquidator"
    (a.liquidators.all fun (n, appointed) => appointed || (generalOf a.partners).any fun p => p.name == n)]

def Liquidation.findings (a : Liquidation) : List (Branch String) :=
  [branch a.name a.atTime.tick? "guard" [liquidatorSource] "Die Kommanditisten sind nicht kraft Gesetzes zur Liquidation berufen" a.guard]

structure Insolvency extends Ctx where
  partners : List Partner
  gpInsolvent : Evidence := .unknown
  kgOpened : Evidence := .unknown
  groundsMet : Evidence := .unknown
  applicationFiled : Evidence := .unknown
  rejectedForLackOfAssets : Evidence := .unknown
  rejectionFinalOn : Option Day := none
  deriving Repr

def Insolvency.soleGp (a : Insolvency) (source : String) : Guard := .all [
  a.base source,
  .fact "Über das Vermögen des Gesellschafters ist das Insolvenzverfahren eröffnet" a.gpInsolvent [source],
  .check "Der Gesellschafter ist der einzige persönlich haftende Gesellschafter" ((generalOf a.partners).length == 1)]

def Insolvency.opened (a : Insolvency) : Guard := .all [
  a.soleGp kgOpenedSource,
  .fact "Über das Vermögen der Kommanditgesellschaft ist das Insolvenzverfahren eröffnet" a.kgOpened [kgOpenedSource]]

def Insolvency.application (a : Insolvency) (source : String) : Guard := .all [
  a.soleGp source,
  .fact "Die Voraussetzungen für die Eröffnung des Insolvenzverfahrens über die Gesellschaft sind erfüllt" a.groundsMet [source],
  .fact "Ein Antrag auf Eröffnung des Insolvenzverfahrens ist gestellt" a.applicationFiled [source]]

def Insolvency.rejected (a : Insolvency) : Guard := .all [
  a.application rejectionSource,
  .fact "Der Antrag ist mangels Masse abgewiesen" a.rejectedForLackOfAssets [rejectionSource],
  .check "Die Abweisung ist rechtskräftig"
    (match a.rejectionFinalOn with
     | some d => notAfter d a.atTime.day
     | none => false)]

def Insolvency.findings (a : Insolvency) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "opened" [kgOpenedSource] "§ 130 Absatz 1 Nummer 3 findet wegen der Eröffnung über die Gesellschaft keine Anwendung" a.opened,
   b "application" [kgApplicationSource] "§ 130 Absatz 1 Nummer 3 findet wegen des Eröffnungsantrags keine Anwendung" (a.application kgApplicationSource),
   b "rejected" [rejectionSource] "Das Ausscheiden nach § 130 Absatz 1 Nummer 3 tritt mit Rechtskraft der Abweisung ein" a.rejected]

namespace Examples

def evaluation : Moment := ⟨date("2026-12-11"), 0⟩
def ctx : Ctx :=
  { name := "Muster-Kommanditgesellschaft", atTime := evaluation, pinnedVersionApplies := .yes, contractDeviates := .no }

def anna : Partner := ⟨"Anna Müller", .natural, none⟩
def verwaltung : Partner := ⟨"Müller Verwaltungs-GmbH", .corporation, none⟩
def karl : Partner := ⟨"Karl Kommanditist", .natural, some 50000⟩
def lena : Partner := ⟨"Lena Kommanditistin", .natural, some 20000⟩

/-! #### § 161 -/

def formation : Formation :=
  { ctx with tradeUnderFirm := .yes, partners := [anna, karl], ohgRuleExists := .yes, sectionDeviates := .no }

/-! #### § 162 -/

def founding : Filing :=
  { ctx with
    kind := .founding, partners := [anna, karl, lena], baseDataComplete := .yes,
    filed := [("Karl Kommanditist", 50000), ("Lena Kommanditistin", 20000)] }
def joining : Filing :=
  { founding with kind := .entry, affected := some ("Lena Kommanditistin", 20000), filed := [("Lena Kommanditistin", 20000)] }
def leaving : Filing :=
  { founding with
    kind := .exit, partners := [anna, karl], affected := some ("Lena Kommanditistin", 20000),
    filed := [("Lena Kommanditistin", 20000)] }

def dispositive : Dispositive := { ctx with internal := .yes }

/-! #### §§ 164 bis 170 -/

def management : Management :=
  { ctx with limitedPartner := .yes, act := .ordinary, partners := ["Anna Müller", "Karl Kommanditist", "Lena Kommanditistin"] }
def extraordinary : Management :=
  { management with act := .extraordinary, resolved := ["Anna Müller", "Karl Kommanditist", "Lena Kommanditistin"] }

def competition : Competition := { ctx with limitedPartner := .yes, activity := .sameTrade, claimUnder118 := .yes }

def information : Information :=
  { ctx with
    limitedPartner := .yes, accountsExist := .yes, copyRequested := .yes, inspectionRequested := .yes,
    inspectionForReview := .yes, informationRequested := .yes, necessary := .yes, suspicion := .no }

def paidShortfall : Shortfall :=
  { ctx with limitedPartner := .yes, agreed := 50000, paid := 50000, shortfall := 120000, shareNum := 1, shareDen := 4 }
def partlyPaidShortfall : Shortfall := { paidShortfall with paid := 20000, claimed := 30000 }

def profit : Profit :=
  { ctx with
    limitedPartner := .yes, paidIn := 50000, capital := 60000, profitShare := 10000, demanded := 10000,
    paidOut := 10000, capitalAtPayout := 60000, laterLoss := 30000, repaymentDemanded := 10000, lossReason := .yes }

def representation : Representation := { ctx with limitedPartner := .yes, basis := .membership }
def unitKg : Representation :=
  { ctx with
    basis := .procuration, partners := [verwaltung, karl, lena], companyHoldsPercent := 100,
    exercisedBy := ["Karl Kommanditist", "Lena Kommanditistin"], agreementOtherwise := .no }

/-! #### §§ 171 bis 173 -/

def liability : Liability :=
  { ctx with
    limitedPartner := .yes, contractSum := 50000, registeredAmount := some 50000,
    registeredOn := some (date("2025-03-01")), appliedSum := 50000, agreed := 50000, paid := 20000,
    creditorClaim := .yes, demanded := 30000 }

def insolvent : Liability :=
  { liability with proceedingOpened := some (date("2026-06-01")), exerciser := .administrator }
def increased : Liability :=
  { liability with contractSum := 80000, published := .yes, demanded := 30000 }
def waived : Liability := { liability with waiverAgreed := .yes, waived := 10000 }
def repaidLiability : Liability := { liability with paid := 50000, repaid := 20000, demanded := 20000 }
def withdrawn : Liability :=
  { liability with paid := 50000, capitalReported := 48000, withdrawal := 5000, demanded := 5000 }
def adjusted : Liability :=
  { withdrawn with capitalReported := 52000, excluded := 4000, capitalApplied := 48000 }
def inShares : Liability :=
  { liability with paid := 50000, inGpShares := 20000, generalPartners := [.corporation], demanded := 20000 }
def entrant : Liability :=
  { liability with entersAsLimited := .yes, entryDay := some (date("2026-09-01")), obligationDay := some (date("2026-03-01")) }
def entrantAgreement : Liability := { liability with agreementExcludes := .yes, thirdParty := .yes }

/-! #### §§ 174, 175 -/

def reduction : Reduction :=
  { ctx with
    oldSum := 50000, newSum := 20000, enteredOn := some (date("2026-08-01")), courtIsSeat := .yes,
    claimDay := date("2026-02-01") }
def change : Change :=
  { ctx with
    oldSum := 50000, newSum := 70000, partners := ["Anna Müller", "Karl Kommanditist"],
    filedBy := ["Anna Müller", "Karl Kommanditist"] }

/-! #### § 176 -/

def preFounding : PreRegistration :=
  { ctx with
    mode := .founding, tradeUnderFirm := .yes, limitedPartner := .yes, participationOn := some (date("2026-02-01")),
    registeredOn := some (date("2026-06-01")), obligationOn := date("2026-04-01"), consent := .yes, creditorKnew := .no }
def preJoining : PreRegistration :=
  { preFounding with
    mode := .joining, entryOn := some (date("2026-05-01")), registeredOn := some (date("2026-08-01")),
    obligationOn := date("2026-05-15") }

/-! #### §§ 177 bis 179 -/

def death : Death := { ctx with limitedPartner := .yes, died := .yes, heirsExist := .yes }

def letter : Letter :=
  { ctx with
    kommanditistNatural := .yes, partners := [verwaltung, karl], basicShown := requiredLetterData,
    partnerDataShown := ["Müller Verwaltungs-GmbH"] }

def liquidation : Liquidation := { ctx with partners := [anna, karl], liquidators := [("Anna Müller", false)] }

def insolvency : Insolvency :=
  { ctx with
    partners := [anna, karl], gpInsolvent := .yes, kgOpened := .yes, groundsMet := .yes, applicationFiled := .yes,
    rejectedForLackOfAssets := .yes, rejectionFinalOn := some (date("2026-11-01")) }

set_option maxHeartbeats 1600000

theorem kg_needs_trade_limited_and_general_partners_and_borrows_ohg_rules :
    formation.kg.established ∧ formation.ohgRules.established ∧
    ({ formation with partners := [karl, lena] } : Formation).kg.established false ∧
    ({ formation with partners := [anna, verwaltung] } : Formation).kg.established false ∧
    ({ formation with tradeUnderFirm := .no } : Formation).purpose.established false ∧
    ({ formation with partners := [anna, ⟨"Karl", .natural, some 0⟩] } : Formation).limited.established false ∧
    ({ formation with sectionDeviates := .yes } : Formation).ohgRules.established false ∧
    founding.founding.established ∧ joining.change.established ∧ leaving.change.established ∧
    ({ founding with filed := [("Karl Kommanditist", 40000), ("Lena Kommanditistin", 20000)] } : Filing).founding.established false ∧
    ({ founding with filed := [("Karl Kommanditist", 50000)] } : Filing).founding.established false ∧
    ({ joining with filed := [] } : Filing).change.established false := by
  decide +kernel

theorem internal_rules_yield_to_contract_except_the_information_right :
    dispositive.defaults.established ∧ ({ dispositive with contractDeviates := .yes } : Dispositive).defaults.established false ∧
    management.excluded.established ∧ extraordinary.resolution.established ∧
    ({ extraordinary with resolved := ["Anna Müller"] } : Management).resolution.established false ∧
    ({ extraordinary with limitedPartner := .no } : Management).excluded.established false ∧
    ({ management with contractDeviates := .yes } : Management).excluded.established false ∧
    competition.free.established ∧ competition.noRemedy.established ∧
    ({ competition with limitedPartner := .no } : Competition).free.established false ∧
    ({ competition with contractDeviates := .yes } : Competition).noRemedy.established false ∧
    information.copy.established ∧ information.inspection.established ∧ information.information.established ∧
    ({ information with necessary := .no, suspicion := .yes } : Information).information.established ∧
    ({ information with necessary := .no } : Information).information.established false ∧
    ({ information with inspectionForReview := .no } : Information).inspection.established false ∧
    ({ information with clause := .excludes, contractDeviates := .yes } : Information).clauseVoid.established ∧
    ({ information with clause := .extends } : Information).clauseVoid.established false := by
  decide +kernel

theorem shortfall_and_profit_are_limited_by_the_paid_contribution_and_the_capital_account :
    paidShortfall.exempt.established ∧ paidShortfall.maxClaim = 0 ∧
    ({ paidShortfall with claimed := 5000 } : Shortfall).exempt.established false ∧
    ({ paidShortfall with claimed := 5000 } : Shortfall).limit.established false ∧
    partlyPaidShortfall.share = 30000 ∧ partlyPaidShortfall.maxClaim = 30000 ∧ partlyPaidShortfall.limit.established ∧
    ({ partlyPaidShortfall with shortfall := 40000, claimed := 12000 } : Shortfall).limit.established false ∧
    ({ partlyPaidShortfall with shortfall := 40000, claimed := 12000 } : Shortfall).maxClaim = 10000 ∧
    profit.claim.established ∧ profit.maxPayout = 10000 ∧ profit.noRepayment.established ∧
    ({ profit with capital := 55000 } : Profit).claim.established false ∧ ({ profit with capital := 55000 } : Profit).maxPayout = 5000 ∧
    ({ profit with capital := 45000 } : Profit).maxPayout = 0 ∧
    ({ profit with demanded := 12000, capital := 70000 } : Profit).claim.established false ∧
    ({ profit with capitalAtPayout := 52000 } : Profit).noRepayment.established false ∧
    ({ profit with laterLoss := 0 } : Profit).noRepayment.established false ∧
    representation.noPower.established ∧ ({ representation with basis := .proxy } : Representation).noPower.established false ∧
    unitKg.unit.established ∧ ({ unitKg with companyHoldsPercent := 90 } : Representation).unit.established false ∧
    ({ unitKg with partners := [verwaltung, anna, karl, lena] } : Representation).unit.established false ∧
    ({ unitKg with exercisedBy := ["Karl Kommanditist"] } : Representation).unit.established false := by
  decide +kernel

theorem liability_is_computed_from_the_sum_the_paid_contribution_and_its_revival :
    liability.sum = 50000 ∧ liability.openAmount = 30000 ∧ liability.direct.established ∧ liability.exclusion.established ∧
    ({ liability with demanded := 35000 } : Liability).exclusion.established false ∧
    ({ liability with demanded := 35000 } : Liability).direct.established ∧
    ({ liability with demanded := 60000 } : Liability).direct.established false ∧
    ({ liability with paid := 50000, demanded := 10000 } : Liability).exclusion.established false ∧
    ({ liability with paid := 50000, demanded := 10000 } : Liability).openAmount = 0 ∧
    insolvent.administrator.established ∧ ({ insolvent with exerciser := .creditor } : Liability).administrator.established false ∧
    ({ insolvent with proceedingEnded := some (date("2026-10-01")) } : Liability).administrator.established false ∧
    liability.registerDecides.established ∧ ({ liability with appliedSum := 30000 } : Liability).registerDecides.established false ∧
    increased.sum = 80000 ∧ increased.increase.established ∧ ({ increased with published := .no, notified := .no } : Liability).increase.established false ∧
    ({ increased with published := .no, notified := .no } : Liability).sum = 50000 ∧
    waived.waiver.established ∧ waived.openAmount = 30000 ∧ ({ waived with waiverAgreed := .no } : Liability).waiver.established false ∧
    repaidLiability.repaidContribution.established ∧ repaidLiability.credited = 30000 ∧ repaidLiability.openAmount = 20000 ∧
    ({ repaidLiability with repaid := 0, demanded := 0 } : Liability).repaidContribution.established false ∧
    withdrawn.revived = 5000 ∧ withdrawn.withdrawalRevives.established ∧
    ({ withdrawn with capitalReported := 52000, demanded := 3000 } : Liability).revived = 3000 ∧
    ({ withdrawn with capitalReported := 60000 } : Liability).withdrawalRevives.established false ∧
    adjusted.capitalAdjusted = 48000 ∧ adjusted.adjustedCapital.established ∧
    ({ adjusted with capitalApplied := 52000 } : Liability).adjustedCapital.established false ∧
    inShares.sharesUnpaid = 20000 ∧ inShares.openAmount = 20000 ∧ (inShares.sharesGuard sharesSource false).established := by
  decide +kernel

theorem entry_and_pre_registration_liability_follow_the_dates_and_the_creditors_knowledge :
    entrant.entrant.established ∧ ({ entrant with obligationDay := some (date("2026-10-01")) } : Liability).entrant.established false ∧
    ({ entrant with entersAsLimited := .no } : Liability).entrant.established false ∧
    ({ entrant with demanded := 35000 } : Liability).entrant.established false ∧
    entrantAgreement.entrantAgreement.established ∧ ({ entrantAgreement with thirdParty := .no } : Liability).entrantAgreement.established false ∧
    preFounding.founding.established ∧ preFounding.joining.established false ∧
    ({ preFounding with creditorKnew := .yes } : PreRegistration).founding.established false ∧
    ({ preFounding with consent := .no } : PreRegistration).founding.established false ∧
    ({ preFounding with obligationOn := date("2026-07-01") } : PreRegistration).founding.established false ∧
    ({ preFounding with obligationOn := date("2026-01-01") } : PreRegistration).founding.established false ∧
    preJoining.joining.established ∧ ({ preJoining with obligationOn := date("2026-04-01") } : PreRegistration).joining.established false ∧
    ({ preJoining with registeredOn := none } : PreRegistration).joining.established ∧
    ({ preJoining with limitedPartner := .no } : PreRegistration).joining.established false := by
  decide +kernel

theorem reduction_filing_succession_letters_liquidation_and_insolvency_follow_their_conditions :
    reduction.earlier.established ∧ reduction.ineffective.established false ∧ reduction.applicable = 50000 ∧
    ({ reduction with claimDay := date("2026-09-01") } : Reduction).applicable = 20000 ∧
    ({ reduction with enteredOn := none } : Reduction).ineffective.established ∧
    ({ reduction with courtIsSeat := .no } : Reduction).ineffective.established ∧
    ({ reduction with enteredOn := some (date("2027-01-01")) } : Reduction).applicable = 50000 ∧
    ({ reduction with claimDay := date("2026-08-01") } : Reduction).earlier.established ∧
    change.filing.established ∧ ({ change with filedBy := ["Anna Müller"] } : Change).filing.established false ∧
    ({ change with newSum := 50000 } : Change).filing.established false ∧
    death.continued.established ∧ ({ death with clause := .dissolution } : Death).continued.established false ∧
    letter.basic.established ∧ letter.partnerData.established ∧
    ({ letter with basicShown := ["Firma", "Sitz"] } : Letter).basic.established false ∧
    ({ letter with partnerDataShown := [] } : Letter).partnerData.established false ∧
    ({ letter with partners := [anna, karl] } : Letter).partnerData.established false ∧
    liquidation.guard.established ∧ ({ liquidation with liquidators := [("Anna Müller", false), ("Karl Kommanditist", false)] } : Liquidation).guard.established false ∧
    ({ liquidation with liquidators := [("Anna Müller", false), ("Karl Kommanditist", true)] } : Liquidation).guard.established ∧
    insolvency.opened.established ∧ insolvency.rejected.established ∧
    ({ insolvency with partners := [anna, verwaltung, karl] } : Insolvency).opened.established false ∧
    ({ insolvency with rejectionFinalOn := some (date("2027-01-01")) } : Insolvency).rejected.established false ∧
    ({ insolvency with rejectedForLackOfAssets := .no } : Insolvency).rejected.established false := by
  decide +kernel

/-! #### Fälle -/

private def mk (premise : String) (id description : String) (findings : List (Branch String)) (t : Option Tick) :
    PackageCase :=
  ⟨"hgb-limited-partnership-" ++ id, description, findings, t, [], [premise]⟩

private def formationCase (id d : String) (a : Formation) : PackageCase :=
  mk "Zweck, Firma und Haftungsstruktur werden aus den Gesellschaftern und als Belege geprüft; die Haftsumme ist ein Betrag in Euro." id d a.findings a.atTime.tick?
private def filingCase (id d : String) (a : Filing) : PackageCase :=
  mk "Verglichen werden die Gesellschafter mit Haftsumme und der Inhalt der Anmeldung; die Angaben nach § 106 Absatz 2 sind ein Beleg." id d a.findings a.atTime.tick?
private def dispositiveCase (id d : String) (a : Dispositive) : PackageCase :=
  mk "Die Abweichung im Gesellschaftsvertrag ist ein Beleg." id d a.findings a.atTime.tick?
private def managementCase (id d : String) (a : Management) : PackageCase :=
  mk "Stellung als Kommanditist und die abweichende Vertragsbestimmung sind Belege; der Beschluss wird aus den beteiligten Gesellschaftern gerechnet." id d a.findings a.atTime.tick?
private def competitionCase (id d : String) (a : Competition) : PackageCase :=
  mk "Stellung als Kommanditist, Einwilligung, Art der Betätigung und die Anspruchsgrundlage sind Eingaben." id d a.findings a.atTime.tick?
private def informationCase (id d : String) (a : Information) : PackageCase :=
  mk "Verlangen, Aufstellung des Jahresabschlusses und Erforderlichkeit sind Belege; die Vertragsklausel wird nach ihrer Wirkung eingeordnet." id d a.findings a.atTime.tick?
private def shortfallCase (id d : String) (a : Shortfall) : PackageCase :=
  mk "Einlage, Fehlbetrag und Verlustverhältnis sind Eingaben; der auf den offenen Einlagebetrag entfallende Teil wird gerechnet." id d a.findings a.atTime.tick?
private def profitCase (id d : String) (a : Profit) : PackageCase :=
  mk "Kapitalanteil, geleisteter Betrag und Gewinn sind Beträge in Euro; die Grenze der Auszahlung wird gerechnet." id d a.findings a.atTime.tick?
private def representationCase (id d : String) (a : Representation) : PackageCase :=
  mk "Grundlage der Befugnis, Beteiligungsquote und wahrnehmende Personen sind Eingaben." id d a.findings a.atTime.tick?
private def liabilityCase (id d : String) (a : Liability) : PackageCase :=
  mk "Haftsumme, Einlage, Rückzahlung, Entnahme und Kapitalanteil sind Beträge in Euro; die offene Haftung und das Wiederaufleben werden gerechnet, Tatsachen zum Gläubiger sind Belege." id d a.findings a.atTime.tick?
private def reductionCase (id d : String) (a : Reduction) : PackageCase :=
  mk "Eintragungstag und Tag der Forderung werden verglichen; der Sitz des Registergerichts ist ein Beleg." id d a.findings a.atTime.tick?
private def changeCase (id d : String) (a : Change) : PackageCase :=
  mk "Die anmeldenden Personen werden mit den Gesellschaftern verglichen." id d a.findings a.atTime.tick?
private def preCase (id d : String) (a : PreRegistration) : PackageCase :=
  mk "Tage der Teilnahme, des Eintritts, der Eintragung und der Begründung werden verglichen; Zustimmung und Kenntnis des Gläubigers sind Belege." id d a.findings a.atTime.tick?
private def deathCase (id d : String) (a : Death) : PackageCase :=
  mk "Tod, Erben und vertragliche Bestimmungen sind Eingaben." id d a.findings a.atTime.tick?
private def letterCase (id d : String) (a : Letter) : PackageCase :=
  mk "Die Angaben auf dem Geschäftsbrief werden mit den Pflichtangaben verglichen." id d a.findings a.atTime.tick?
private def liquidationCase (id d : String) (a : Liquidation) : PackageCase :=
  mk "Die berufenen Liquidatoren werden mit den persönlich haftenden Gesellschaftern verglichen." id d a.findings a.atTime.tick?
private def insolvencyCase (id d : String) (a : Insolvency) : PackageCase :=
  mk "Insolvenzverfahren, Antrag und Abweisung sind Belege; der Rechtskrafttag wird mit dem Prüftag verglichen." id d a.findings a.atTime.tick?

def cases : List PackageCase := [
  formationCase "formation-regular" "Eine Gesellschaft für ein Handelsgewerbe unter gemeinschaftlicher Firma hat eine persönlich haftende Gesellschafterin und einen Kommanditisten." formation,
  formationCase "formation-only-limited" "Alle Gesellschafter haften nur beschränkt." { formation with partners := [karl, lena] },
  formationCase "formation-only-general" "Kein Gesellschafter hat eine Haftsumme; es handelt sich um eine offene Handelsgesellschaft." { formation with partners := [anna, verwaltung] },
  formationCase "formation-no-trade" "Der Zweck ist nicht auf ein Handelsgewerbe gerichtet." { formation with tradeUnderFirm := .no },
  formationCase "formation-zero-sum" "Die Haftsumme des einzigen Kommanditisten beträgt null." { formation with partners := [anna, ⟨"Karl", .natural, some 0⟩] },
  formationCase "formation-ohg-rule-displaced" "Der Abschnitt über die Kommanditgesellschaft schreibt für den Punkt etwas anderes vor." { formation with sectionDeviates := .yes },
  formationCase "formation-ohg-rule-open" "Ob eine Vorschrift der offenen Handelsgesellschaft passt, ist ungeklärt." { formation with ohgRuleExists := .unknown },
  filingCase "filing-founding" "Die Gründung wird mit den Kommanditisten und ihren Haftsummen angemeldet." founding,
  filingCase "filing-wrong-sum" "Für einen Kommanditisten ist eine zu niedrige Haftsumme angemeldet." { founding with filed := [("Karl Kommanditist", 40000), ("Lena Kommanditistin", 20000)] },
  filingCase "filing-missing-limited-partner" "Ein Kommanditist fehlt in der Anmeldung." { founding with filed := [("Karl Kommanditist", 50000)] },
  filingCase "filing-base-data-missing" "Die Angaben nach § 106 Absatz 2 fehlen." { founding with baseDataComplete := .no },
  filingCase "filing-entry" "Ein Kommanditist tritt ein und wird mit Haftsumme angemeldet." joining,
  filingCase "filing-entry-missing" "Der eintretende Kommanditist ist nicht angemeldet." { joining with filed := [] },
  filingCase "filing-exit" "Das Ausscheiden eines Kommanditisten wird mit seiner Haftsumme angemeldet." leaving,
  dispositiveCase "dispositive-regular" "Der Gesellschaftsvertrag enthält keine abweichende Bestimmung." dispositive,
  dispositiveCase "dispositive-deviation" "Der Gesellschaftsvertrag regelt das Innenverhältnis abweichend." { dispositive with contractDeviates := .yes },
  dispositiveCase "dispositive-open" "Ob der Gesellschaftsvertrag abweicht, ist ungeklärt." { dispositive with contractDeviates := .unknown },
  managementCase "management-ordinary" "Ein Kommanditist will ein gewöhnliches Geschäft führen." management,
  managementCase "management-extraordinary-all" "Alle Gesellschafter beschließen ein außergewöhnliches Geschäft." extraordinary,
  managementCase "management-extraordinary-missing-vote" "Ein Kommanditist fehlt beim Beschluss über ein außergewöhnliches Geschäft." { extraordinary with resolved := ["Anna Müller", "Karl Kommanditist"] },
  managementCase "management-general-partner" "Die handelnde Person ist persönlich haftende Gesellschafterin." { management with limitedPartner := .no },
  managementCase "management-contract" "Der Gesellschaftsvertrag räumt dem Kommanditisten die Geschäftsführung ein." { management with contractDeviates := .yes },
  competitionCase "competition-limited-partner" "Ein Kommanditist macht ohne Einwilligung Geschäfte im Handelszweig der Gesellschaft; die Gesellschaft verlangt Schadensersatz nach § 118." competition,
  competitionCase "competition-general-partner" "Ein persönlich haftender Gesellschafter macht Geschäfte im Handelszweig." { competition with limitedPartner := .no },
  competitionCase "competition-contractual-ban" "Der Gesellschaftsvertrag verbietet dem Kommanditisten den Wettbewerb." { competition with contractDeviates := .yes },
  competitionCase "competition-none" "Der Kommanditist betätigt sich nicht im Wettbewerb." { competition with activity := .noActivity },
  competitionCase "competition-similar-company" "Ein Kommanditist ist persönlich haftender Gesellschafter einer gleichartigen Gesellschaft." { competition with activity := .similarAsGeneralPartner },
  informationCase "information-regular" "Ein Kommanditist verlangt Abschrift, Einsicht und Auskunft." information,
  informationCase "information-no-accounts" "Ein Jahresabschluss ist nicht aufgestellt." { information with accountsExist := .no },
  informationCase "information-inspection-not-for-review" "Die Einsicht dient nicht der Überprüfung des Jahresabschlusses." { information with inspectionForReview := .no },
  informationCase "information-not-necessary" "Die Auskunft ist nicht erforderlich und es besteht kein Verdacht." { information with necessary := .no },
  informationCase "information-suspicion" "Es besteht Grund zur Annahme unredlicher Geschäftsführung." { information with necessary := .no, suspicion := .yes },
  informationCase "information-clause-excludes" "Der Gesellschaftsvertrag schließt die Rechte aus." { information with clause := .excludes, contractDeviates := .yes },
  informationCase "information-clause-restricts" "Der Gesellschaftsvertrag beschränkt die Rechte zuwider." { information with clause := .restricts, contractDeviates := .yes },
  informationCase "information-clause-extends" "Der Gesellschaftsvertrag räumt zusätzliche Rechte ein." { information with clause := .extends, contractDeviates := .yes },
  informationCase "information-not-limited-partner" "Die verlangende Person ist persönlich haftende Gesellschafterin." { information with limitedPartner := .no },
  shortfallCase "shortfall-paid" "Die Einlage ist voll geleistet; gegen den Kommanditisten wird nichts verlangt." paidShortfall,
  shortfallCase "shortfall-paid-claimed" "Trotz voll geleisteter Einlage werden 5 000 Euro verlangt." { paidShortfall with claimed := 5000 },
  shortfallCase "shortfall-partly-paid" "Von der Einlage von 50 000 Euro sind 20 000 Euro geleistet; verlangt werden 30 000 Euro." partlyPaidShortfall,
  shortfallCase "shortfall-partly-paid-too-much" "Der anteilige Fehlbetrag beträgt nur 10 000 Euro, verlangt werden 12 000 Euro." { partlyPaidShortfall with shortfall := 40000, claimed := 12000 },
  shortfallCase "shortfall-no-ratio" "Das Verlustverhältnis hat keinen Nenner." { partlyPaidShortfall with shareDen := 0 },
  profitCase "profit-regular" "Der Kapitalanteil von 60 000 Euro liegt um den Gewinn über der geleisteten Einlage von 50 000 Euro." profit,
  profitCase "profit-capital-reduced-by-loss" "Der Kapitalanteil liegt durch Verlust unter der geleisteten Einlage." { profit with capital := 45000 },
  profitCase "profit-would-fall-below" "Die Auszahlung würde den Kapitalanteil unter den geleisteten Betrag senken." { profit with capital := 55000 },
  profitCase "profit-above-share" "Verlangt wird mehr als der zugewiesene Gewinn." { profit with demanded := 12000, capital := 70000 },
  profitCase "profit-unlawful-payout" "Der Gewinn wurde bezogen, obwohl der Kapitalanteil dadurch unter den geleisteten Betrag fiel." { profit with capitalAtPayout := 52000 },
  profitCase "profit-no-later-loss" "Es sind keine späteren Verluste eingetreten." { profit with laterLoss := 0 },
  representationCase "representation-membership" "Ein Kommanditist will die Gesellschaft kraft seiner Gesellschafterstellung vertreten." representation,
  representationCase "representation-proxy" "Der Kommanditist handelt auf Grund einer besonderen Vollmacht." { representation with basis := .proxy },
  representationCase "representation-unit" "Die Gesellschaft hält alle Anteile an ihrer einzigen persönlich haftenden Gesellschafterin; die Kommanditisten üben die Rechte aus." unitKg,
  representationCase "representation-unit-partly-held" "Die Gesellschaft hält nur 90 Prozent der Anteile." { unitKg with companyHoldsPercent := 90 },
  representationCase "representation-unit-two-general" "Es gibt zwei persönlich haftende Gesellschafter." { unitKg with partners := [verwaltung, anna, karl, lena] },
  representationCase "representation-unit-agreement" "Eine abweichende Vereinbarung weist die Rechte anders zu." { unitKg with agreementOtherwise := .yes },
  representationCase "representation-unit-wrong-exerciser" "Nur ein Kommanditist nimmt die Rechte wahr." { unitKg with exercisedBy := ["Karl Kommanditist"] },
  liabilityCase "liability-regular" "Von der Haftsumme von 50 000 Euro sind 20 000 Euro geleistet; ein Gläubiger verlangt 30 000 Euro." liability,
  liabilityCase "liability-above-open" "Der Gläubiger verlangt 35 000 Euro, offen sind 30 000 Euro." { liability with demanded := 35000 },
  liabilityCase "liability-above-sum" "Der Gläubiger verlangt 60 000 Euro, mehr als die Haftsumme." { liability with demanded := 60000 },
  liabilityCase "liability-paid" "Die Einlage ist voll geleistet; der Gläubiger verlangt 10 000 Euro." { liability with paid := 50000, demanded := 10000 },
  liabilityCase "liability-no-claim" "Eine Verbindlichkeit der Gesellschaft besteht nicht." { liability with creditorClaim := .no },
  liabilityCase "liability-claim-open" "Ob die Verbindlichkeit besteht, ist ungeklärt." { liability with creditorClaim := .unknown },
  liabilityCase "insolvency-administrator" "Der Insolvenzverwalter nimmt die Kommanditisten in Anspruch." insolvent,
  liabilityCase "insolvency-creditor-sues" "Ein einzelner Gläubiger nimmt den Kommanditisten während des Verfahrens in Anspruch." { insolvent with exerciser := .creditor },
  liabilityCase "insolvency-not-yet-opened" "Das Insolvenzverfahren wird erst 2027 eröffnet." { insolvent with proceedingOpened := some (date("2027-01-01")) },
  liabilityCase "insolvency-ended" "Das Insolvenzverfahren ist bereits aufgehoben." { insolvent with proceedingEnded := some (date("2026-10-01")) },
  liabilityCase "register-amount" "Die Haftsumme ist mit 50 000 Euro eingetragen und so angesetzt." liability,
  liabilityCase "register-amount-differs" "Angesetzt wird eine andere Haftsumme als die eingetragene." { liability with appliedSum := 30000 },
  liabilityCase "register-not-yet-entered" "Die Eintragung erfolgt erst im Jahr 2027." { liability with registeredOn := some (date("2027-01-01")) },
  liabilityCase "increase-published" "Die Haftsumme wurde auf 80 000 Euro erhöht und handelsüblich kundgemacht; eingetragen sind 50 000 Euro." increased,
  liabilityCase "increase-secret" "Die Erhöhung auf 80 000 Euro ist weder eingetragen noch kundgemacht oder mitgeteilt." { increased with published := .no, notified := .no },
  liabilityCase "increase-none" "Die Haftsumme ist unverändert." liability,
  liabilityCase "waiver-void" "Die gestundete Einlage von 10 000 Euro bleibt den Gläubigern gegenüber offen." waived,
  liabilityCase "waiver-none" "Eine Vereinbarung über Erlass oder Stundung besteht nicht." { waived with waiverAgreed := .no },
  liabilityCase "repaid-revives" "Von der geleisteten Einlage von 50 000 Euro sind 20 000 Euro zurückgezahlt." repaidLiability,
  liabilityCase "repaid-none" "Die Einlage wurde nicht zurückbezahlt." { repaidLiability with repaid := 0, demanded := 0 },
  liabilityCase "withdrawal-below" "Der Kapitalanteil von 48 000 Euro liegt unter der Haftsumme; 5 000 Euro Gewinn werden entnommen." withdrawn,
  liabilityCase "withdrawal-partly" "Die Entnahme von 5 000 Euro senkt den Kapitalanteil von 52 000 Euro um 3 000 Euro unter die Haftsumme." { withdrawn with capitalReported := 52000, demanded := 3000 },
  liabilityCase "withdrawal-within" "Der Kapitalanteil bleibt auch nach der Entnahme über der Haftsumme." { withdrawn with capitalReported := 60000 },
  liabilityCase "capital-adjusted" "Vom ausgewiesenen Kapitalanteil von 52 000 Euro sind 4 000 Euro nach § 253 Absatz 6 Satz 2 abzuziehen." adjusted,
  liabilityCase "capital-not-adjusted" "Der Kapitalanteil von 52 000 Euro wird ohne Abzug angesetzt." { adjusted with capitalApplied := 52000 },
  liabilityCase "shares-contribution" "Die Einlage ist in Höhe von 20 000 Euro durch Anteile an der Komplementär-GmbH erbracht." inShares,
  liabilityCase "shares-natural-gp" "Neben der GmbH ist eine natürliche Person persönlich haftende Gesellschafterin." { inShares with generalPartners := [.corporation, .natural] },
  liabilityCase "shares-exception" "Eine Kommanditgesellschaft mit natürlicher Person als persönlich haftendem Gesellschafter ist persönlich haftende Gesellschafterin." { inShares with generalPartners := [.corporation, .partnershipWithNatural] },
  liabilityCase "entrant-prior" "Ein Kommanditist tritt im September 2026 ein; die Forderung stammt vom März 2026." entrant,
  liabilityCase "entrant-later-obligation" "Die Verbindlichkeit entsteht erst nach dem Eintritt." { entrant with obligationDay := some (date("2026-10-01")) },
  liabilityCase "entrant-as-general-partner" "Der Gesellschafter tritt nicht als Kommanditist ein." { entrant with entersAsLimited := .no },
  liabilityCase "entrant-above-open" "Der Gläubiger verlangt mehr als den offenen Betrag." { entrant with demanded := 35000 },
  liabilityCase "entrant-agreement-void" "Die Gesellschafter vereinbaren, dass der Eintretende für Altverbindlichkeiten nicht haftet; der Gläubiger ist nicht beteiligt." entrantAgreement,
  liabilityCase "entrant-agreement-creditor-party" "Der Gläubiger hat der Haftungsfreistellung zugestimmt." { entrantAgreement with thirdParty := .no },
  reductionCase "reduction-old-creditor" "Die Haftsumme wird von 50 000 auf 20 000 Euro herabgesetzt und im August 2026 eingetragen; die Forderung stammt vom Februar 2026." reduction,
  reductionCase "reduction-new-creditor" "Die Forderung entsteht erst nach der Eintragung." { reduction with claimDay := date("2026-09-01") },
  reductionCase "reduction-not-entered" "Die Herabsetzung ist nicht eingetragen." { reduction with enteredOn := none },
  reductionCase "reduction-wrong-court" "Die Eintragung erfolgte nicht beim Gericht des Sitzes." { reduction with courtIsSeat := .no },
  reductionCase "reduction-same-day" "Die Forderung entsteht am Tag der Eintragung." { reduction with claimDay := date("2026-08-01") },
  reductionCase "reduction-no-reduction" "Die Haftsumme wird nicht herabgesetzt." { reduction with newSum := 50000 },
  changeCase "change-all-partners" "Alle Gesellschafter melden die Erhöhung an." change,
  changeCase "change-partner-missing" "Ein Gesellschafter wirkt an der Anmeldung nicht mit." { change with filedBy := ["Anna Müller"] },
  changeCase "change-no-change" "Die Haftsumme bleibt gleich." { change with newSum := 50000 },
  preCase "pre-founding" "Die Gesellschaft nimmt ab Februar 2026 am Rechtsverkehr teil und wird im Juni eingetragen; die Verbindlichkeit entsteht im April." preFounding,
  preCase "pre-founding-creditor-knew" "Dem Gläubiger war die Stellung als Kommanditist bekannt." { preFounding with creditorKnew := .yes },
  preCase "pre-founding-no-consent" "Der Kommanditist hat der Teilnahme am Rechtsverkehr nicht zugestimmt." { preFounding with consent := .no },
  preCase "pre-founding-after-registration" "Die Verbindlichkeit entsteht erst nach der Eintragung." { preFounding with obligationOn := date("2026-07-01") },
  preCase "pre-founding-before-participation" "Die Verbindlichkeit entsteht vor der Teilnahme am Rechtsverkehr." { preFounding with obligationOn := date("2026-01-01") },
  preCase "pre-founding-no-trade" "Der Zweck ist kein Handelsgewerbe." { preFounding with tradeUnderFirm := .no },
  preCase "pre-joining" "Ein Kommanditist tritt im Mai ein, der Eintritt wird im August eingetragen; die Verbindlichkeit entsteht Mitte Mai." preJoining,
  preCase "pre-joining-before-entry" "Die Verbindlichkeit entsteht vor dem Eintritt." { preJoining with obligationOn := date("2026-04-01") },
  preCase "pre-joining-not-registered" "Der Eintritt ist noch nicht eingetragen." { preJoining with registeredOn := none },
  preCase "pre-joining-general-partner" "Der Eintretende ist persönlich haftender Gesellschafter." { preJoining with limitedPartner := .no },
  deathCase "death-regular" "Ein Kommanditist stirbt; der Gesellschaftsvertrag schweigt." death,
  deathCase "death-dissolution" "Der Gesellschaftsvertrag sieht die Auflösung beim Tod vor." { death with clause := .dissolution },
  deathCase "death-no-heirs" "Es gibt keine Erben." { death with heirsExist := .no },
  deathCase "death-alive" "Der Kommanditist lebt." { death with died := .no },
  letterCase "letter-regular" "Der Geschäftsbrief nennt die Pflichtangaben und die Verwaltungs-GmbH als persönlich haftende Gesellschafterin." letter,
  letterCase "letter-missing-number" "Die Registernummer fehlt." { letter with basicShown := ["Firma", "Sitz", "Registergericht"] },
  letterCase "letter-missing-gp-data" "Die Angaben zur persönlich haftenden Gesellschafterin fehlen." { letter with partnerDataShown := [] },
  letterCase "letter-natural-gp" "Eine natürliche Person ist persönlich haftende Gesellschafterin." { letter with partners := [anna, karl] },
  letterCase "letter-no-natural-limited-partner" "Kein Kommanditist ist eine natürliche Person." { letter with kommanditistNatural := .no },
  liquidationCase "liquidation-general-partner" "Die persönlich haftende Gesellschafterin liquidiert." liquidation,
  liquidationCase "liquidation-limited-partner" "Auch der Kommanditist wird ohne Berufung als Liquidator behandelt." { liquidation with liquidators := [("Anna Müller", false), ("Karl Kommanditist", false)] },
  liquidationCase "liquidation-appointed" "Der Kommanditist ist durch Beschluss zum Liquidator berufen." { liquidation with liquidators := [("Anna Müller", false), ("Karl Kommanditist", true)] },
  liquidationCase "liquidation-no-limited-partner" "Es gibt keinen Kommanditisten." { liquidation with partners := [anna, verwaltung] },
  insolvencyCase "insolvency-kg-opened" "Die einzige persönlich haftende Gesellschafterin ist insolvent; auch über die Gesellschaft ist das Verfahren eröffnet." insolvency,
  insolvencyCase "insolvency-application-only" "Über die Gesellschaft ist nur ein Antrag gestellt, die Eröffnungsvoraussetzungen liegen vor." { insolvency with kgOpened := .no, rejectedForLackOfAssets := .no, rejectionFinalOn := none },
  insolvencyCase "insolvency-two-general-partners" "Es gibt zwei persönlich haftende Gesellschafter." { insolvency with partners := [anna, verwaltung, karl] },
  insolvencyCase "insolvency-gp-solvent" "Über das Vermögen der persönlich haftenden Gesellschafterin ist kein Verfahren eröffnet." { insolvency with gpInsolvent := .no },
  insolvencyCase "insolvency-no-application" "Es ist kein Antrag gestellt und das Verfahren nicht eröffnet." { insolvency with kgOpened := .no, applicationFiled := .no },
  insolvencyCase "insolvency-rejected-final" "Der Antrag wurde mangels Masse abgewiesen; die Abweisung ist seit November 2026 rechtskräftig." { insolvency with kgOpened := .no },
  insolvencyCase "insolvency-rejected-not-final" "Die Abweisung mangels Masse ist noch nicht rechtskräftig." { insolvency with kgOpened := .no, rejectionFinalOn := some (date("2027-01-01")) },
  insolvencyCase "insolvency-rejected-other-reason" "Der Antrag wurde aus einem anderen Grund abgewiesen." { insolvency with kgOpened := .no, rejectedForLackOfAssets := .no }
]

end Examples

def package : Package :=
  ⟨"limited-partnership", "Kommanditgesellschaft: Begriff, Innenverhältnis und Haftung der Kommanditisten nach §§ 161–179 HGB", Examples.cases⟩

end GermanLegalLean.HGB.LimitedPartnership
