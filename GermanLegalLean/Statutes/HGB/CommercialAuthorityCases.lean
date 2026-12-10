import GermanLegalLean.Statutes.HGB.CommercialAuthority
import GermanLegalLean.Statutes.HGB.ProcurationGrantCases

namespace GermanLegalLean.HGB.CommercialAuthority
namespace Examples

def base := ProcurationGrant.Examples.direct
def owner := base.operation.business.operator
def agent := "Eva Brandt"
def grant : Grant := ⟨base.operation,base.merchantBasis,agent,.business,.representative,base.received,.yes,.yes,.yes⟩
def sale : Transaction := ⟨"Vertrag A","Warenverkauf",.ordinary,[],.yes⟩
def review : Review := ⟨grant,owner,agent,"Kundin Hartmann",base.operation.atTime,sale,none,[]⟩
def extraordinary : Review := { review with transaction := { sale with customaryForMandate := .no } }
def marketOpen : Review := { review with transaction := { sale with customaryForMandate := .unknown } }
def salesMandate : Review := { review with grant := { grant with mandate := .transactionType "Warenverkauf" } }
def unrelatedMandate : Review := { review with grant := { grant with mandate := .transactionType "Einkauf" } }
def single : Review := { review with grant := { grant with mandate := .particularTransactions [sale.id] } }
def incidentalSale : Transaction := ⟨"Erfüllung A","Lieferung",.ordinary,[sale.id,"Warenverkauf"],.yes⟩
def incidentalInKind : Review := { salesMandate with transaction := incidentalSale }
def incidentalToSingle : Review := { single with transaction := incidentalSale }
def anotherSingle : Review := { review with grant := { grant with mandate := .particularTransactions ["Vertrag B"] } }
def noGrant : Review := { review with grant := { grant with conferredByAuthorisedPerson := .no } }
def expired : Review := { review with grant := { grant with inForce := .no } }
def otherAgent : Review := { review with agent := "Unbestellte Person" }
def loan : Review := { review with transaction := ⟨"Kredit A","Finanzierung",.borrowing,[],.yes⟩ }
def landSale : Review := { review with transaction := ⟨"Grundstück A","Grundstücksgeschäft",.landTransfer,[],.yes⟩ }
def encumbrance : Review := { landSale with transaction := { landSale.transaction with kind := .landEncumbrance } }
def landPurchase : Review := { landSale with transaction := { landSale.transaction with kind := .ordinary } }
def bill : Review := { review with transaction := ⟨"Wechsel A","Wechsel",.billOfExchange,[],.yes⟩ }
def suit : Review := { review with transaction := ⟨"Klage A","Rechtsstreit",.litigation,[],.yes⟩ }
def loanGrant : SpecialGrant :=
  ⟨owner,agent,[.borrowing],some [loan.transaction.id],base.received,.yes,.yes⟩
def authorisedLoan : Review := { loan with specialGrant := some loanGrant }
def unlistedBorrowing : Review := { authorisedLoan with transaction := { loan.transaction with id := "Kredit B" } }
def lapsedLoanGrant : SpecialGrant := { loanGrant with inForce := .no }
def lapsedSpecial : Review := { authorisedLoan with specialGrant := some lapsedLoanGrant }
def wrongSpecialKind : Review := { landSale with specialGrant := some loanGrant }
def hiddenLimit : Review := { review with restrictions := [⟨.yes,.no,.no⟩] }
def knownLimit : Review := { review with restrictions := [⟨.yes,.yes,.no⟩] }
def chargeableLimit : Review := { review with restrictions := [⟨.yes,.no,.yes⟩] }
def unrelatedLimit : Review := { review with restrictions := [⟨.no,.yes,.yes⟩] }
def knowledgeOpen : Review := { review with restrictions := [⟨.yes,.unknown,.no⟩] }

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem ordinary_scope_tracks_mandate_and_usual_incidental_acts :
    review.ordinaryExtent.established ∧ salesMandate.ordinaryExtent.established ∧
    incidentalInKind.ordinaryExtent.established ∧ single.ordinaryExtent.established ∧
    incidentalToSingle.ordinaryExtent.established ∧ extraordinary.ordinaryExtent.established false ∧
    unrelatedMandate.ordinaryExtent.established false ∧ anotherSingle.ordinaryExtent.established false ∧
    noGrant.ordinaryExtent.established false ∧ expired.ordinaryExtent.established false := by decide

theorem all_statutory_exceptions_require_authority_for_same_act :
    loan.authorityBeforeOtherRestrictions.established false ∧
    landSale.authorityBeforeOtherRestrictions.established false ∧
    encumbrance.authorityBeforeOtherRestrictions.established false ∧
    bill.authorityBeforeOtherRestrictions.established false ∧ suit.authorityBeforeOtherRestrictions.established false ∧
    landPurchase.authorityBeforeOtherRestrictions.established ∧ authorisedLoan.specialGrantCovers.established ∧
    authorisedLoan.authorityBeforeOtherRestrictions.established ∧ unlistedBorrowing.specialGrantCovers.established false ∧
    wrongSpecialKind.specialGrantCovers.established false ∧ lapsedSpecial.specialGrantCovers.established false := by decide

theorem other_restriction_requires_knowledge_or_chargeable_ignorance :
    hiddenLimit.authorisedTowardsThirdParty.established ∧
    knownLimit.otherRestrictionOpposable.established ∧ chargeableLimit.otherRestrictionOpposable.established ∧
    knownLimit.authorisedTowardsThirdParty.established false ∧ chargeableLimit.authorisedTowardsThirdParty.established false ∧
    unrelatedLimit.authorisedTowardsThirdParty.established ∧
    !(knowledgeOpen.authorisedTowardsThirdParty.established || knowledgeOpen.authorisedTowardsThirdParty.established false) := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let a : CompanyRegister.Assessment := ⟨r.actingFor,r.atTime,r.grant.operation.pinnedVersionApplies⟩
  ⟨"hgb-commercial-authority-" ++ id,details,[
    a.finding ordinarySource [ordinarySource] "Das Geschäft fällt in den gewöhnlichen Umfang der übertragenen Aufgaben"
      r.ordinaryExtent,
    a.finding specialSource [specialSource] "Das Geschäft zählt zu den gesetzlichen Ausnahmegeschäften"
      r.transaction.kind.requiresSpecialGrant,
    a.finding "special-grant-effective" [specialSource] "Die besondere Ermächtigung gilt für das konkrete Ausnahmegeschäft"
      r.specialGrantCovers,
    a.finding restrictionSource [restrictionSource] "Die Beschränkung ist dem Dritten wegen Kenntnis oder Kennenmüssens entgegenzuhalten"
      r.otherRestrictionOpposable,
    a.finding "authorised-towards-third-party" [ordinarySource,specialSource,restrictionSource]
      "Die Handlungsvollmacht erfasst das Geschäft gegenüber dem konkreten Dritten"
      r.authorisedTowardsThirdParty],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "ordinary" "Die allgemeine Handlungsvollmacht erfasst den gewöhnlichen Warenverkauf." review,
  row "extraordinary" "Das Geschäft ist für dieses Handelsgewerbe atypisch." extraordinary,
  row "custom-open" "Ob der Vorgang bei diesem Betrieb gewöhnlich ist, bleibt offen." marketOpen,
  row "transaction-type" "Die Artvollmacht erfasst den übertragenen Warenverkauf." salesMandate,
  row "outside-type" "Eine Einkaufsvollmacht wird für einen Verkauf herangezogen." unrelatedMandate,
  row "particular-transaction" "Die Vollmacht bezeichnet genau dieses Einzelgeschäft." single,
  row "incidental-to-type" "Die Lieferung dient gewöhnlich der Vornahme von Geschäften der übertragenen Art." incidentalInKind,
  row "incidental-to-single" "Die Lieferung ist ein üblicher Teil der Durchführung des ausdrücklich erfassten Einzelgeschäfts." incidentalToSingle,
  row "outside-single" "Die Vollmacht bezeichnet ein anderes Einzelgeschäft." anotherSingle,
  row "no-grant" "Eine wirksame ausdrückliche oder schlüssige Erteilung fehlt." noGrant,
  row "expired" "Die ursprünglich erteilte Handlungsvollmacht ist erloschen." expired,
  row "different-agent" "Das Geschäft nimmt eine andere als die bestellte Person vor." otherAgent,
  row "loan" "Der Bevollmächtigte nimmt ein Darlehen ohne besondere Ermächtigung auf." loan,
  row "land-sale" "Der Bevollmächtigte veräußert ein Grundstück ohne besondere Ermächtigung." landSale,
  row "encumbrance" "Der Bevollmächtigte belastet ein Grundstück ohne besondere Ermächtigung." encumbrance,
  row "land-purchase" "Der branchentypische Grundstückskauf ist keine Grundstücksveräußerung durch den Vertretenen." landPurchase,
  row "bill" "Der Bevollmächtigte geht ohne besondere Ermächtigung eine Wechselverbindlichkeit ein." bill,
  row "suit" "Der Bevollmächtigte führt ohne besondere Ermächtigung einen Prozess." suit,
  row "special-loan" "Für genau die fragliche Darlehensaufnahme liegt eine wirksame besondere Ermächtigung vor." authorisedLoan,
  row "unlisted-loan" "Die besondere Ermächtigung benennt ein anderes Darlehen." unlistedBorrowing,
  row "expired-special-grant" "Die besondere Ermächtigung für die Darlehensaufnahme war bereits erloschen." lapsedSpecial,
  row "wrong-special-kind" "Die besondere Ermächtigung zur Darlehensaufnahme betrifft keine Grundstücksveräußerung." wrongSpecialKind,
  row "unknown-limit" "Der Geschäftsgegner kennt eine interne Preisgrenze ohne Fahrlässigkeit nicht." hiddenLimit,
  row "known-limit" "Der Geschäftsgegner kennt die interne Preisgrenze." knownLimit,
  row "chargeable-ignorance" "Der Geschäftsgegner hätte die interne Preisgrenze kennen müssen." chargeableLimit,
  row "unrelated-limit" "Die bekannte Preisgrenze betrifft ein anderes Geschäft." unrelatedLimit,
  row "knowledge-open" "Ob der Geschäftsgegner die einschlägige Preisgrenze tatsächlich kannte, bleibt offen." knowledgeOpen
]

end Examples

def package : BGB.Package :=
  ⟨"commercial-authority","Umfang, Ausnahmegeschäfte und sonstige Beschränkungen nach § 54 HGB",Examples.cases⟩

end GermanLegalLean.HGB.CommercialAuthority
