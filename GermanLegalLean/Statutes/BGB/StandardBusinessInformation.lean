import GermanLegalLean.Statutes.BGB.PaidBusinessManagement
import GermanLegalLean.Statutes.BGB.LeaseNoticeEvidence

namespace GermanLegalLean.BGB.StandardBusinessInformation

open PaidBusinessManagement (fact gap chronology)
open PerformanceBreach (Occurrence)
open Obligations (Datum)
open LeaseNoticeEvidence (Access)

abbrev standardSource := "bgb.675a.1.public-business-manager-provides-standard-price-and-expense-information"
abbrev mannerSource := "bgb.675a.1.information-is-free-and-in-text-form"
abbrev individualSource := "bgb.675a.1.actual-price-determination-under-section-315-excepts"
abbrev statutorySource := "bgb.675a.1.binding-statutory-price-rule-excepts"

inductive PublicCapacity where
  | appointed (appointment : String) (currentlyAuthorisedForThisBusiness : Evidence)
  | offered (announcement : Occurrence) (actuallyOfferedThisServiceToThePublic : Evidence)
  | privateOnly | unknown | disputed
  deriving Repr

structure Review where
  provider : String
  standardOperation : String
  asOf : Tick
  role : PublicCapacity
  regularlyRecurringStandardBusiness : Evidence := .unknown
  sourceVersionApplies : Evidence := .unknown
  deriving Repr

def Review.applies (r : Review) : Guard := .all [
  .check "Öffentlich auftretender Geschäftsbesorger und konkreter Standardvorgang sind bezeichnet"
    (!r.provider.isEmpty && !r.standardOperation.isEmpty),
  fact standardSource "Gepinnter Rechtsstand gilt für den geprüften Vorgang" r.sourceVersionApplies,
  fact standardSource "Der bezeichnete standardisierte Vorgang fällt bei dieser Geschäftsbesorgung regelmäßig an"
    r.regularlyRecurringStandardBusiness,
  match r.role with
  | .appointed appointed applicable => .all [
    .check "Öffentliche Bestellung des Geschäftsbesorgers ist konkret bezeichnet" !appointed.isEmpty,
    fact standardSource "Öffentliche Bestellung umfasst bei der Bewertung genau diese Geschäftsbesorgung" applicable]
  | .offered announcement publicOffer => .all [
    .check "Öffentliches Erbieten ist als Vorgang bezeichnet" !announcement.name.isEmpty,
    announcement.observed r.asOf "Der Geschäftsbesorger hat sich tatsächlich öffentlich erboten" [standardSource],
    fact standardSource "Das öffentliche Erbieten gilt genau dieser Geschäftsbesorgung" publicOffer]
  | .privateOnly => fact standardSource "Der Geschäftsbesorger ist öffentlich bestellt oder hat sich öffentlich erboten" .no
  | .unknown => gap standardSource "Öffentliche Bestellung oder öffentliches Erbieten"
  | .disputed => fact standardSource "Öffentliche Bestellung oder öffentliches Erbieten ist streitig" .disputed]

inductive PriceCategory where
  | fee | expense
  deriving BEq, Repr

structure PricePosition where
  provider : String
  business : String
  component : String
  kind : PriceCategory
  pertainsToThisStandardBusiness : Evidence := .unknown
  deriving Repr

def PricePosition.bound (p : PricePosition) (r : Review) : Guard := .all [
  .check "Die Entgelt- oder Auslagenposition gehört genau zu diesem Anbieter und Standardvorgang"
    (p.provider == r.provider && p.business == r.standardOperation && !p.component.isEmpty),
  fact standardSource "Entgelt oder Auslage ist dem bezeichneten Standardgeschäft rechtlich zugeordnet"
    p.pertainsToThisStandardBusiness]

inductive DeterminationRoute where
  | partyDeclaration (declarant counterparty : String) (issued : Occurrence) (acquired : Option Access)
      (lawfullyDeterminingParty : Evidence)
  | judgment (ruling : Occurrence) (bindingDeterminationUnderSection315 : Evidence)
  | unknown | disputed
  deriving Repr

structure PriceDetermination where
  provider : String
  operation : String
  component : String
  category : PriceCategory
  route : DeterminationRoute
  satisfiesSection315ForThisPrice : Evidence := .unknown
  deriving Repr

def PriceDetermination.applies (p : PriceDetermination) (position : PricePosition) (r : Review) : Guard :=
  if p.provider != r.provider || p.operation != r.standardOperation || p.component != position.component ||
      p.category != position.kind then
    gap individualSource "Eigenständige Prüfung einer Preisfestsetzung für genau dieses Entgelt oder diese Auslage"
  else .all [
  fact individualSource "Eine Preisfestsetzung nach § 315 BGB erfasst diesen Preis rechtswirksam und im geprüften Umfang"
    p.satisfiesSection315ForThisPrice,
  match p.route with
  | .partyDeclaration declarant counterparty stated access authorised =>
    let (reached,when) := Access.recorded access stated.name counterparty r.asOf individualSource
    let stamp := match access with
      | some (.assessed review) => some review.stamp
      | some (.fromReceipt actual) => actual.toStamp? stated.name counterparty
      | none => none
    .all [
      .check "Bestimmung von einem konkret bezeichneten Beteiligten gegenüber dem anderen Teil ist zugeordnet"
        (!declarant.isEmpty && !counterparty.isEmpty && declarant != counterparty && !stated.name.isEmpty &&
          (declarant == r.provider || counterparty == r.provider)),
      stated.observed r.asOf "Bestimmung ist tatsächlich erklärt" [individualSource],
      fact individualSource "Erklärende Partei hat gegenüber dieser anderen Partei das Preisbestimmungsrecht" authorised,
      reached,
      match when,stamp with
      | some received, some observation =>
        if observation.madeAt != stated.atTime then
          fact individualSource "Preisfestsetzung und Zugangsbeleg weisen unterschiedliche Abgabezeiten aus" .disputed
        else .check "Zugang bei der anderen Partei ist nach der Abgabe festgestellt" (stated.atTime ≤ received)
      | _,_ => gap individualSource "Tatsächlich rechtlich festgestellter Zugang dieser Preisbestimmung"]
  | .judgment ruling binding => .all [
      .check "Bestimmendes Urteil für genau die Preisposition ist als Vorgang bezeichnet" !ruling.name.isEmpty,
      ruling.observed r.asOf "Gericht hat die konkrete Preisbestimmung tatsächlich vorgenommen" [individualSource],
      fact individualSource "Die Bestimmung durch Urteil ist rechtswirksam nach § 315 Abs. 3 Satz 2" binding]
  | .unknown => gap individualSource "Tatsächliche Preisbestimmung nach § 315, etwa Erklärung oder Urteil"
  | .disputed => fact individualSource "Preisfestsetzung nach § 315 ist streitig" .disputed]

structure LegalPrice where
  provider : String
  operation : String
  component : String
  category : PriceCategory
  authority : String
  currentlyBindsThisExactPosition : Evidence := .unknown
  deriving Repr

def LegalPrice.applies (l : LegalPrice) (p : PricePosition) (r : Review) : Guard :=
  if l.provider != r.provider || l.operation != r.standardOperation || l.component != p.component ||
      l.category != p.kind then
    gap statutorySource "Verbindliche gesetzliche Regelung für genau dieses Entgelt oder diese Auslage"
  else .all [
    .check "Rechtsgrundlage der gesetzlichen Preisregelung ist bestimmt" !l.authority.isEmpty,
    fact statutorySource "Diese Rechtsgrundlage regelt die bezeichnete Preisposition verbindlich im geprüften Rechtsstand"
      l.currentlyBindsThisExactPosition]

structure Exceptions where
  determination : Datum (Option PriceDetermination) := .unknown
  legalPrice : Datum (Option LegalPrice) := .unknown
  deriving Repr

def Exceptions.applies (e : Exceptions) (p : PricePosition) (r : Review) : Guard := .any [
  e.determination.checked "Tatsächliche Festsetzung nach § 315 für die konkrete Position" [individualSource] fun
    | none => fact individualSource "Preis der bezeichneten Position ist nach § 315 tatsächlich festgesetzt" .no
    | some assessed => assessed.applies p r,
  e.legalPrice.checked "Verbindliche gesetzliche Regelung der konkreten Position" [statutorySource] fun
    | none => fact statutorySource "Preis der bezeichneten Position ist gesetzlich verbindlich geregelt" .no
    | some assessed => assessed.applies p r]

def PricePosition.informationOwed (p : PricePosition) (r : Review) (e : Exceptions) : Guard :=
  .all [r.applies,p.bound r,.deny (e.applies p r)]

inductive TextDistribution where
  | addressed (writing : Form.DeclarationFacts)
  | generallyAvailable (writing : Form.DeclarationFacts) (legallySatisfiesAddressRequirementForThisNotice : Evidence)
  deriving Repr

def TextDistribution.complies : TextDistribution → Guard
  | .addressed message => Form.textForm {declarations := .single message}
  | .generallyAvailable message scope => .all [
    fact mannerSource "Allgemeine Bereitstellung erfüllt im konkreten Fall rechtlich die Adressatenanforderung der Textform" scope,
    Form.textForm {declarations := .single {message with personallyAddressed := scope}}]

structure Disclosure where
  provider : String
  business : String
  component : String
  kind : PriceCategory
  supplied : Occurrence
  distribution : TextDistribution
  informationChargeCents : Datum Nat := .unknown
  actuallyAvailableForThisBusiness : Evidence := .unknown
  actuallyProvidesTheRelevantPriceInformation : Evidence := .unknown
  deriving Repr

def Disclosure.suffices (d : Disclosure) (p : PricePosition) (r : Review) (e : Exceptions) : Guard := .all [
  p.informationOwed r e,
  .check "Information betrifft denselben Anbieter, Vorgang und Betragstyp"
    (d.provider == p.provider && d.business == p.business && d.component == p.component && d.kind == p.kind &&
      !d.supplied.name.isEmpty),
  d.supplied.observed r.asOf "Die einschlägigen Informationen wurden tatsächlich bereitgestellt" [standardSource],
  match r.role with
  | .offered announced _ => chronology standardSource [announced,d.supplied]
  | _ => .top,
  fact standardSource "Die Information war für diese Geschäftsbesorgung im maßgeblichen Zeitpunkt zugänglich"
    d.actuallyAvailableForThisBusiness,
  fact standardSource "Inhalt bezeichnet die einschlägigen Entgelte und Auslagen im Umfang der Position"
    d.actuallyProvidesTheRelevantPriceInformation,
  d.distribution.complies,
  d.informationChargeCents.checked "Entgelt für die Bereitstellung genau dieser Information" [mannerSource] fun price =>
    .check "Der Informationszugang selbst ist unentgeltlich" (price == 0)]

end GermanLegalLean.BGB.StandardBusinessInformation
