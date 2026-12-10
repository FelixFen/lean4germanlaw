import GermanLegalLean.Statutes.HGB.Commission395
import GermanLegalLean.Statutes.HGB.Commission383Cases

namespace GermanLegalLean.HGB.Commission395
namespace Examples

def purchase : Commission383.Contract :=
  { Commission383.Examples.securitiesPurchase with subjectId := "Wechsel 17" }

def proper : Review :=
  ⟨purchase,purchase.subjectId,.yes,.occurred ⟨date("2026-06-03"),0⟩,.yes,.no⟩

def reserved : Review := { proper with reservation := .yes }
def unusual : Review := { proper with customaryManner := .no }
def withoutEndorsement : Review := { proper with endorsed := .absent }
def laterEndorsement : Review := { proper with endorsed := .occurred ⟨date("2026-12-11"),0⟩ }
def unresolved : Review := { proper with customaryManner := .unknown, reservation := .disputed }
def wrongBill : Review := { proper with billId := "Wechsel 18" }
def sale : Review := { proper with contract := { purchase with direction := .sale } }

theorem custom_and_reservation_are_distinct_requirements :
    proper.endorsesInCustomaryManner.established ∧ proper.endorsesWithoutReservation.established ∧
    reserved.endorsesInCustomaryManner.established ∧ reserved.endorsesWithoutReservation.established false ∧
    unusual.endorsesInCustomaryManner.established false ∧ unusual.endorsesWithoutReservation.established := by decide

theorem rule_requires_endorsement_of_the_purchased_bill :
    withoutEndorsement.endorsesInCustomaryManner.established false ∧
    laterEndorsement.endorsesWithoutReservation.established false ∧ wrongBill.endorsesInCustomaryManner.established false ∧
    sale.endorsesWithoutReservation.established false ∧
    !(unresolved.endorsesWithoutReservation.established || unresolved.endorsesWithoutReservation.established false) := by decide

private def row (id description : String) (r : Review) : BGB.PackageCase :=
  let a := r.contract.assessment
  ⟨"hgb-commission-395-" ++ id,description,[
    a.finding customarySource [customarySource] "Das Indossament des angekauften Wechsels erfolgt in üblicher Weise"
      r.endorsesInCustomaryManner,
    a.finding unqualifiedSource [unqualifiedSource] "Das Indossament des angekauften Wechsels ist ohne Vorbehalt"
      r.endorsesWithoutReservation],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "customary-unqualified" "Der Kommissionär indossiert den angekauften Wechsel üblich und ohne Vorbehalt." proper,
  row "customary-but-reserved" "Das Indossament erfolgt in üblicher Weise, enthält aber einen wirksamen Haftungsvorbehalt." reserved,
  row "unusual-unqualified" "Der Wechsel wird ohne Vorbehalt in unüblicher Weise indossiert." unusual,
  row "no-endorsement" "Der Wechsel wurde gekauft. Ein Indossament ist ausgeblieben." withoutEndorsement,
  row "later-endorsement" "Der vorgelegte Zeitnachweis betrifft ein Indossament nach dem Prüfzeitpunkt." laterEndorsement,
  row "reservations-disputed" "Üblichkeit und Vorbehalt bleiben im Sachverhalt ungeklärt." unresolved,
  row "other-bill" "Das Indossament bezieht sich auf einen anderen Wechsel." wrongBill,
  row "sale-not-purchase" "Der Kommissionsauftrag betrifft den Verkauf eines Wechsels." sale
]

end Examples

def package : BGB.Package :=
  ⟨"commission-395","Indossament bei Wechselankauf nach § 395 HGB",Examples.cases⟩

end GermanLegalLean.HGB.Commission395
