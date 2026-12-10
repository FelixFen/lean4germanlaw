import GermanLegalLean.Statutes.HGB.WarehouseReceiptTradition
import GermanLegalLean.Statutes.HGB.WarehouseReceiptEffectCases

namespace GermanLegalLean.HGB.WarehouseReceiptTradition
namespace Examples

def receipt := WarehouseReceiptEffect.Examples.receipt
def first := WarehouseReceiptEffect.Examples.first
def successor := WarehouseReceiptEffect.Examples.successor
def direct : PossessionAtAcquisition := ⟨"Lager Nord","Palette K8",
  WarehouseReceiptEffect.Examples.firstEvent.when?,.direct .yes⟩
def initial : Tradition := ⟨receipt,first.acquisition,first.taker,direct⟩
def indirect : PossessionAtAcquisition := { direct with instant := WarehouseReceiptEffect.Examples.transferredEvent.when?, mode := .indirect "Hilfslager T" .yes }
def subsequent : Tradition := ⟨receipt,successor.acquisition,successor.taker,indirect⟩
def noPossession : Tradition := { initial with possession := { direct with mode := .none } }
def wrongGoods : Tradition := { initial with possession := { direct with goods := "Palette K9" } }
def earlierPossession : Tradition := { subsequent with possession := direct }
def unclearPossession : Tradition := { subsequent with possession := { indirect with mode := .unresolved } }
def noNamedTaker : Tradition := { initial with taker := "Cem" }
def noTransfer : Tradition := { subsequent with acquisition := WarehouseReceiptEffect.Examples.fakeTransfer.acquisition }
def sameCustodian : Tradition := { subsequent with possession := { indirect with mode := .indirect "Lager Nord" .yes } }

theorem first_issuance_with_possession_substitutes_for_physical_delivery :
    initial.firstEquivalent.established ∧ noPossession.firstEquivalent.established false ∧
    wrongGoods.firstEquivalent.established false ∧ noNamedTaker.firstEquivalent.established false := by decide

theorem later_transfer_requires_qualifying_possession_at_that_transfer :
    subsequent.transferEquivalent.established ∧ earlierPossession.transferEquivalent.established false ∧
    noTransfer.transferEquivalent.established false ∧ sameCustodian.transferEquivalent.established false ∧
    !(unclearPossession.transferEquivalent.established || unclearPossession.transferEquivalent.established false) := by decide

def row (id details : String) (t : Tradition) : BGB.PackageCase :=
  let a := t.receipt.issue.assessment
  ⟨"hgb-warehouse-receipt-tradition-" ++ id,details,[
    a.finding firstSource [firstSource] "Die Begebung an den benannten Empfänger steht der Übergabe des Lagerguts gleich"
      t.firstEquivalent,
    a.finding transferSource [transferSource] "Die Übertragung an den Dritten steht der Übergabe des Lagerguts gleich"
      t.transferEquivalent],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "first-taker" "Bei Begebung an die im Lagerschein benannte Empfängerin hat der Lagerhalter das Gut unmittelbar in Besitz." initial,
  row "without-possession" "Der Lagerhalter hat den Besitz an der Ware bei der Begebung bereits verloren." noPossession,
  row "unrelated-goods" "Die Besitzfeststellung betrifft eine andere Palette." wrongGoods,
  row "different-first-taker" "Der erste Nehmer ist im Lagerschein nicht als empfangsberechtigt benannt." noNamedTaker,
  row "indirect-possession" "Bei der weiteren Übertragung hält ein Besitzmittler dieselbe Palette für den Lagerhalter." subsequent,
  row "historical-possession" "Der Besitz des Lagerhalters ist nur zum Zeitpunkt der ersten Begebung belegt." earlierPossession,
  row "invalid-transfer" "Der spätere Besitzer hat den Schein nicht wirksam übertragen erhalten." noTransfer,
  row "custodian-mismatch" "Die Feststellung bezeichnet den Lagerhalter selbst als seinen Besitzmittler." sameCustodian,
  row "possession-open" "Ob der Lagerhalter im Übertragungszeitpunkt noch Besitz hatte, ist ungeklärt." unclearPossession
]

end Examples

def package : BGB.Package :=
  ⟨"warehouse-receipt-tradition","Begebung und Übertragung als Übergabeersatz nach § 475g HGB",Examples.cases⟩

end GermanLegalLean.HGB.WarehouseReceiptTradition
