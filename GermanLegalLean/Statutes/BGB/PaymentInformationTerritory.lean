import GermanLegalLean.Statutes.BGB.PaymentServiceScope
import GermanLegalLean.Statutes.BGB.AvoidanceGrounds

namespace GermanLegalLean.BGB.PaymentInformationTerritory

open PaidBusinessManagement (fact gap)
open PaymentServiceScope (Reference Contract)
open AvoidanceGrounds (Moment)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev outerPartSource := "bgb.675d.6.1.1.outside-eea-parts-of-certain-payments"
abbrev outsideCurrencySource := "bgb.675d.6.1.1.a.non-eea-currency-with-both-endpoint-providers-in-eea"
abbrev mixedSource := "bgb.675d.6.1.1.b.payment-with-providers-inside-and-outside-eea"
abbrev allOutsideSource := "bgb.675d.6.1.2.no-participating-provider-in-eea"
abbrev speedSource := "bgb.675d.6.2.no-specified-maximum-execution-time-information-for-eea-part"
abbrev refundSource := "bgb.675d.6.3.no-specified-refund-information-for-mixed-payment-eea-part"

def reformStart : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2018 1 13,0⟩

inductive TransitionScope where
  | entireRelationship
  | thisPayment (id : String) (processingBegan : Datum Moment)
      (processingActuallyBeganForThisPayment : Evidence)
  deriving Repr

inductive TimeRegime where
  | underArticle229Section45 (relationshipBegan : Datum Moment)
      (coversExecutionOfPayments : Evidence) (question : TransitionScope)
  | directlyAssigned (currentVersionLegallyApplicable : Evidence)
  | unknown | disputed
  deriving Repr

def TimeRegime.current (v : TimeRegime) (payment : String) (asOf : Moment) (source : String) : Guard :=
  match v with
  | .underArticle229Section45 since executed question => .all [
    fact source "Geprüftes Schuldverhältnis hat rechtlich die Ausführung von Zahlungsvorgängen zum Gegenstand" executed,
    since.checked "Zeitpunkt der Entstehung dieses Schuldverhältnisses nach Art. 229 § 45 EGBGB" [source] fun beginning => .all [
      .check "Schuldverhältnis ist im Prüfzeitpunkt bereits entstanden" (beginning.noLaterThan asOf),
      if reformStart.noLaterThan beginning then
        fact source "Seit dem 13. Januar 2018 entstandenes Schuldverhältnis unterliegt dem Recht ab diesem Datum" .yes
      else match question with
        | .entireRelationship =>
          fact source "Das vor dem Stichtag entstandene Schuldverhältnis unterliegt in dieser vertragsbezogenen Frage bereits der Neufassung" .no
        | .thisPayment identifier start identified => .all [
          .check "Übergangsrechtliche Abwicklung betrifft genau den geprüften einzelnen Zahlungsvorgang"
            (!identifier.isEmpty && identifier == payment),
          fact source "Beginn der Abwicklung genau dieses Zahlungsvorgangs ist rechtlich zugeordnet" identified,
          start.checked "Beginn der Abwicklung des einzelnen Zahlungsvorgangs bei älterem Schuldverhältnis" [source] fun initiated =>
            .all [
              .check "Abwicklung beginnt nach Entstehung des Schuldverhältnisses und spätestens bei Bewertung"
                (beginning.noLaterThan initiated && initiated.noLaterThan asOf),
              .check "Der einzelne Vorgang unterliegt ab dem 13. Januar 2018 begonnenen Abwicklungsvorschriften"
                (reformStart.noLaterThan initiated)]]]]
  | .directlyAssigned applicable =>
    fact source "Gepinnter Rechtsstand ist für die konkret bezeichnete Zahlungsdienstfrage rechtlich zugeordnet" applicable
  | .unknown => gap source "Zeitlicher Anwendungsbereich der Zahlungsdienstregeln"
  | .disputed => fact source "Anwendbare Rechtsfassung der bezeichneten Zahlungsdienstfrage ist streitig" .disputed

def TimeRegime.currentForThirdPartyAccountAccess (v : TimeRegime) (payment : String) (asOf : Moment)
    (source : String) : Guard :=
  match v with
  | .underArticle229Section45 begins covered _ => .all [
    fact source "Genau das geprüfte Schuldverhältnis hat die Ausführung von Zahlungsvorgängen zum Gegenstand" covered,
    begins.checked "Entstehung des von § 675f Abs. 3 erfassten Rechtsverhältnisses" [source] fun first => .all [
      .check "Dieses Rechtsverhältnis ist bei der Bewertung bereits entstanden" (first.noLaterThan asOf),
      .check "Für § 675f Abs. 3 gilt der Stichtag 13. Januar 2018 auch bei bestehendem älteren Rechtsverhältnis"
        (reformStart.noLaterThan asOf)]]
  | _ => v.current payment asOf source

inductive Geography where
  | eea | outsideEea | unknown | disputed
  deriving BEq, Repr

def Geography.isInEea (l : Geography) (source : String) : Guard :=
  fact source "Der konkrete Beteiligtenstandort oder die Abwicklung dieses Bestandteils liegt im EWR"
    (match l with | .eea => .yes | .outsideEea => .no | .unknown => .unknown | .disputed => .disputed)

inductive Currency where
  | euro
  | other (iso : String) (currencyOfAnEeaStateAtThisTime : Evidence)
  | unknown | disputed
  deriving Repr

def Currency.inEea (c : Currency) (source : String) : Guard :=
  match c with
  | .euro => fact source "Euro ist Währung eines EWR-Staates" .yes
  | .other code applicable => .all [
    if code == "EUR" then fact source "Währung ist zugleich als Euro und als andere Währung erfasst" .disputed
    else .check "Verwendete Nicht-Euro-Währung ist durch ihre Kennung bestimmt" !code.isEmpty,
    fact source "Die bestimmte Währung ist im Zeitbezug eine Währung eines EWR-Staates" applicable]
  | .unknown => gap source "Währung des konkreten Zahlungsvorgangs und ihre EWR-Zuordnung"
  | .disputed => fact source "Währung des konkreten Zahlungsvorgangs ist streitig" .disputed

def Currency.notEuro (c : Currency) (source : String) : Guard :=
  match c with
  | .euro => fact source "Zahlungsvorgang erfolgt in einer anderen Währung als Euro" .no
  | .other code _ =>
    if code == "EUR" then fact source "Währung ist zugleich als Euro und als andere Währung erfasst" .disputed
    else .check "Der konkrete Vorgang erfolgt in der bestimmten Nicht-Euro-Währung" !code.isEmpty
  | .unknown => gap source "Für diesen Zahlungsvorgang verwendete Währung"
  | .disputed => fact source "Währung des konkreten Zahlungsvorgangs ist streitig" .disputed

inductive Role where
  | payersProvider | payeesProvider | initiatingProvider | intermediateOnly | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure ProviderSite where
  payment : String
  entity : String
  site : String
  role : Role
  place : Geography
  participatingThroughAContractWithPaymentUser : Evidence := .unknown
  deriving Repr

def ProviderSite.involved (p : ProviderSite) (payment source : String) : Guard := .all [
  .check "Beteiligte Einrichtung und tatsächlich handelnde Stelle betreffen genau diesen Vorgang"
    (p.payment == payment && !p.entity.isEmpty && !p.site.isEmpty),
  match p.role with
  | .intermediateOnly =>
    fact source "Reine zwischengeschaltete Stelle hat den vertraglichen Nutzerbezug eines maßgeblichen Zahlungsdienstleisters" .no
  | .unknown => gap source "Genauer Nutzerbezug des beteiligten Zahlungsdienstleisters"
  | .disputed => fact source "Rolle der beteiligten Stelle ist streitig" .disputed
  | _ =>
    fact source "Tatsächlich beteiligter Zahlungsdienstleister hat den bezeichneten vertraglichen Nutzerbezug"
      p.participatingThroughAContractWithPaymentUser]

def ProviderSite.inRegion (p : ProviderSite) (payment source : String) (eea : Bool) : Guard :=
  .all [p.involved payment source,if eea then p.place.isInEea source else .deny (p.place.isInEea source)]

structure Transaction where
  scope : Reference
  payment : String
  component : String
  placeOfComponent : Geography
  currency : Currency
  sites : List ProviderSite
  allRelevantProvidersKnown : Evidence := .unknown
  scopesAreLegallyAssignedToThisPayment : Evidence := .unknown
  deriving Repr

private def conflictingLocations (a b : ProviderSite) : Bool :=
  a.entity == b.entity && a.site == b.site &&
    ((a.place == .eea && b.place == .outsideEea) || (a.place == .outsideEea && b.place == .eea))

def Transaction.consistentSites (t : Transaction) (source : String) : Guard :=
  let current := t.sites.filter (·.payment == t.payment)
  if current.any (fun row => current.any (conflictingLocations row)) then
    fact source "Dieselbe tatsächlich handelnde Stelle wird gleichzeitig innerhalb und außerhalb des EWR verortet" .disputed
  else if (current.map (fun row => (row.entity,row.site,row.role))).Nodup then .top
  else fact source "Akte enthält mehrere räumliche Feststellungen für dieselbe Rolle derselben Stelle" .disputed

def Transaction.bound (t : Transaction) (scope : Reference) (payment source : String) : Guard :=
  if t.scope != scope || t.payment != payment || t.payment.isEmpty || t.component.isEmpty then
    gap source "Geographische Prüfung für genau diesen Zahlungsvorgang und Vertragsbestandteil"
  else .all [
  fact source "Tatsächliche Durchführung und Belegenheit der geprüften Bestandteile und Dienstleister sind fallbezogen eingeordnet"
    (if t.scopesAreLegallyAssignedToThisPayment == .no then .unknown else t.scopesAreLegallyAssignedToThisPayment),
  t.consistentSites source]

def Transaction.possibleUnlisted (t : Transaction) (source : String) : Guard :=
  fact source "Ein weiterer für den Zahlungsvorgang rechtlich erheblicher Zahlungsdienstleister ist zu berücksichtigen"
    (absentEvidence t.allRelevantProvidersKnown)

def Transaction.endpointIsInEea (t : Transaction) (role : Role) (source : String) : Guard :=
  let probes := t.sites.map fun p =>
    if p.role == role then p.inRegion t.payment source true
    else if p.payment != t.payment then .bottom
    else match p.role with
      | .unknown => gap source "Zuordnung der Stelle zur konkreten Zahler- oder Empfängerseite"
      | .disputed => fact source "Zuordnung der Stelle zur konkreten Zahler- oder Empfängerseite ist streitig" .disputed
      | _ => .bottom
  .any (probes ++ [t.possibleUnlisted source])

def Transaction.bothInEeaWithOutsideCurrency (t : Transaction) : Guard := .all [
  t.consistentSites outsideCurrencySource,
  .deny (t.currency.inEea outsideCurrencySource),
  t.endpointIsInEea .payersProvider outsideCurrencySource,
  t.endpointIsInEea .payeesProvider outsideCurrencySource]

def Transaction.mixedProviders (t : Transaction) : Guard :=
  let pair := fun (inside outside : ProviderSite) => Guard.all [
    .check "Mindestens zwei verschiedene Zahlungsdienstleister sind an diesem Vorgang beteiligt"
      (inside.entity != outside.entity),
    inside.inRegion t.payment mixedSource true,outside.inRegion t.payment mixedSource false]
  .all [t.consistentSites mixedSource,
    .any (t.sites.flatMap (fun a => t.sites.map (pair a)) ++ [t.possibleUnlisted mixedSource])]

def Transaction.noneInEea (t : Transaction) : Guard :=
  let atLeastOne := Guard.any ((t.sites.map (fun p => p.involved t.payment allOutsideSource)) ++ [t.possibleUnlisted allOutsideSource])
  let anyIn := Guard.any ((t.sites.map (fun p => p.inRegion t.payment allOutsideSource true)) ++ [t.possibleUnlisted allOutsideSource])
  .all [t.consistentSites allOutsideSource,atLeastOne,.deny anyIn]

def Transaction.outsidePart (t : Transaction) : Guard := .all [
  .deny (t.placeOfComponent.isInEea outerPartSource),
  .any [t.bothInEeaWithOutsideCurrency,t.mixedProviders]]

def Transaction.thirdStateScope (t : Transaction) : Guard := .any [t.outsidePart,t.noneInEea]

inductive InformationTopic where
  | precontractFrameworkMaximumTime
  | beforeExecutionMaximumTime
  | precontractSingleMaximumTime
  | precontractFrameworkPullRefund
  | rest
  deriving BEq, DecidableEq, Repr

def Transaction.insideNamedExclusion (t : Transaction) (item : InformationTopic) : Guard :=
  let within := t.placeOfComponent.isInEea speedSource
  match item with
  | .precontractFrameworkMaximumTime | .beforeExecutionMaximumTime | .precontractSingleMaximumTime =>
    .all [within,.any [t.bothInEeaWithOutsideCurrency,t.mixedProviders],
      fact speedSource "Die konkret benannte Information zur Höchstausführungsfrist entfällt für diesen inneren Bestandteil" .yes]
  | .precontractFrameworkPullRefund =>
    .all [within,t.mixedProviders,
      fact refundSource "Bei gemischter Beteiligung entfällt die konkret benannte Erstattungsinformation auch für den inneren Bestandteil" .yes]
  | .rest => .bottom

inductive TerritoryEvidence where
  | transaction (t : Transaction)
  | noExcludingContext (legallyEstablishedForThisQuestion : Evidence)
  | unknown | disputed
  deriving Repr

inductive ReviewPhase where
  | formed
  | prospective (proposal : Occurrence) (intendedPaymentAgreementIsIdentified : Evidence)
  deriving Repr

structure Context where
  contract : Contract
  payment : String
  asOf : Moment
  germanLawApplies : Evidence := .unknown
  temporal : TimeRegime
  territory : TerritoryEvidence
  phase : ReviewPhase := .formed
  deriving Repr

def Context.boundWithVersion (c : Context) (source : String) (version : Guard) : Guard := .all [
  (match c.phase with
    | .formed => c.contract.bound source
    | .prospective proposal addressed => .all [
      c.contract.ref.identified,
      .check "Tatsächlicher vorvertraglicher Bezug ist konkret bezeichnet" !proposal.name.isEmpty,
      proposal.observed c.contract.asOf "Das bezeichnete vorvertragliche Geschäft wird tatsächlich vorbereitet" [source],
      fact source "Das beabsichtigte Schuldverhältnis und sein für diese Frage maßgeblicher Rechtsstand sind zugeordnet"
        addressed]),
  .check "Zeitbezug des Zahlungsdienstvertrags entspricht der konkreten juristischen Bewertung"
    (c.asOf.tick? == some c.contract.asOf),
  fact source "Anwendbares deutsches Recht ist für die geprüfte Zahlung oder Vertragsfrage festgestellt" c.germanLawApplies,
  version]

def Context.bound (c : Context) (source : String) : Guard :=
  c.boundWithVersion source (c.temporal.current c.payment c.asOf source)

def Context.subtitleApplies (c : Context) (target : PaymentServiceScope.Target) : Guard :=
  match c.phase with
  | .formed => c.contract.subtitleApplies target
  | .prospective .. =>
    match c.contract.basis with
    | .paymentService terms => .all [terms.qualifies c.contract.ref,
      match terms.services with
      | .accountInformation _ => target.accountException
      | _ => .top]
    | .electronicMoney terms => terms.qualifies c.contract.ref
    | .other => fact target.source "Das beabsichtigte Geschäft ist ein erfasster Zahlungsdienstvertrag" .no
    | .unknown => gap target.source "Inhalt und Einordnung des beabsichtigten Zahlungsdienstvertrags"
    | .disputed => fact target.source "Einordnung des beabsichtigten Zahlungsdienstvertrags ist streitig" .disputed

def Context.thirdStateScope (c : Context) : Guard :=
  match c.territory with
  | .transaction t =>
    let assigned := t.bound c.contract.ref c.payment outerPartSource
    if assigned.established then .all [assigned,t.thirdStateScope] else assigned
  | .noExcludingContext classified =>
    fact outerPartSource "Für diese konkrete Vertragsfrage ist eine räumliche Ausnahme nach § 675d Abs. 6 Satz 1 ausgeschlossen"
      (absentEvidence classified)
  | .unknown => gap outerPartSource "Räumlicher Anwendungsbereich und belegte Standorte des Zahlungsvorgangs"
  | .disputed => fact outerPartSource "Räumlicher Bezug der bezeichneten Zahlung ist streitig" .disputed

def Context.informationPermittedByTerritory (c : Context) (item : InformationTopic) : Guard := .all [
  .deny c.thirdStateScope,
  match c.territory with
  | .transaction t =>
    let assigned := t.bound c.contract.ref c.payment outerPartSource
    if assigned.established then .deny (t.insideNamedExclusion item) else assigned
  | _ => .top]

end GermanLegalLean.BGB.PaymentInformationTerritory
