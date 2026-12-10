import GermanLegalLean.Statutes.BGB.PaymentOrderAccess

namespace GermanLegalLean.BGB.PaymentTransferContext

open PaidBusinessManagement (fact gap)
open PaymentOrderAccess (OrderCase)

/-- Die Rechtsfrage betrifft einen bezeichneten Teil eines Zahlungsvorgangs.
    Der Sitz der beteiligten Anbieter und der Ort dieses Teils bleiben getrennt. -/
structure Context where
  order : OrderCase
  geographic : PaymentInformationTerritory.Transaction
  recipientProvider : String
  recipientProviderAssignedToThisPayment : Evidence := .unknown
  deriving Repr

def Context.bound (c : Context) (source : String) : Guard := .all [
  c.order.bound source,
  c.geographic.bound c.order.context.scope c.order.payment.id source,
  .check "Zahlungsdienstleister des Empfängers ist für genau diesen Zahlungsvorgang bezeichnet" !c.recipientProvider.isEmpty,
  (if c.geographic.sites.any (fun site =>
      site.payment == c.order.payment.id && site.participatingThroughAContractWithPaymentUser == .yes &&
      ((site.role == .payersProvider && site.entity != c.order.context.scope.serviceProvider) ||
        (site.role == .payeesProvider && site.entity != c.recipientProvider))) then
      fact source "Behauptete Rolle eines Enddienstleisters widerspricht der identifizierten Vertrags- und Auftragsakte" .disputed
    else .top),
  fact source "Zahlungsdienstleister des Empfängers ist dem konkret bezeichneten Vorgang rechtlich zugeordnet"
    c.recipientProviderAssignedToThisPayment]

def Context.territoryFor (c : Context) (relationship : PaymentServiceAgreements.Context) :
    PaymentInformationTerritory.Context :=
  ⟨relationship.contract,c.order.payment.id,relationship.evaluated,relationship.applicableGermanLaw,relationship.temporal,
    .transaction {c.geographic with scope := relationship.scope},.formed⟩

def Context.recipientRelationship (c : Context) (r : PaymentServiceAgreements.Context) (source : String) : Guard := .all [
  r.common source,r.temporal.current c.order.payment.id r.evaluated source,
  r.role.isPayee source,
  .check "Der bezeichnete Zahlungsdienstvertrag verbindet genau den Zahlungsempfänger mit seinem tatsächlich beteiligten Anbieter"
    (r.scope.user == c.order.payment.payee && r.scope.serviceProvider == c.recipientProvider &&
      r.evaluated.tick? == c.order.context.evaluated.tick?)]

def Context.insideExceptionalCurrency (c : Context) (source : String) : Guard := .all [
  c.geographic.placeOfComponent.isInEea source,c.geographic.bothInEeaWithOutsideCurrency]

def Context.insideNamedException (c : Context) (source : String) : Guard := .all [
  c.geographic.placeOfComponent.isInEea source,
  .any [c.geographic.bothInEeaWithOutsideCurrency,c.geographic.mixedProviders]]

def Context.knownSite (c : Context) (actor site : String) (role : PaymentInformationTerritory.Role)
    (source : String) : Guard :=
  if actor.isEmpty || site.isEmpty then gap source "Bezeichnung der tatsächlich handelnden Stelle"
  else
    let relevant := c.geographic.sites.filter (fun p =>
      p.payment == c.order.payment.id && p.entity == actor && p.site == site)
    .any ((relevant.map fun p =>
      if p.role == role then
        if role == .intermediateOnly then
          fact source "Die bestätigte Standortakte weist den Anbieter als zwischengeschaltete Stelle aus" .yes
        else p.involved c.order.payment.id source
      else match p.role with
        | .unknown => gap source "Rolle der bezeichneten tatsächlich handelnden Stelle"
        | .disputed => fact source "Rolle der bezeichneten tatsächlich handelnden Stelle ist streitig" .disputed
        | _ => .bottom) ++ [c.geographic.possibleUnlisted source])

end GermanLegalLean.BGB.PaymentTransferContext
