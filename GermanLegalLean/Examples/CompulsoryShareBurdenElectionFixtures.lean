import GermanLegalLean.Statutes.BGB.CompulsoryShareElections

namespace GermanLegalLean.Examples.CompulsoryShareBurdenElectionFixtures

open GermanLegalLean.BGB
open CompulsoryShareBasics.Examples (anna heir probate)
open TestamentaryLegacyAllocation (Scope)
open TestamentaryLegacyElection (Choice Declaration ElectiveGift Facts)

def scope (asOf : Tick := 400) : Scope := ⟨
  ⟨⟨⟨probate.id,"Pflichtteilsberechtigte Person zugleich mit Vermächtnis bedacht",asOf,.yes⟩,
      "Letzter Wille T37",probate.decedent,.at 110⟩,
    "Vermächtnisbedingung C24",probate.estate,160,.yes,.yes,.unknown,.unknown⟩,
  "Abgrenzbares Geldvermächtnis", "Ganze Zuwendung C24", .yes⟩

def grant : ElectiveGift := ⟨⟨scope,.yes⟩,anna.beneficiary.id,.yes⟩

def allocated (atTime : Tick := 400) : TestamentaryLegacyAllocation.Burden.Facts :=
  ⟨⟨scope atTime,.yes⟩,heir.person,⟨grant.key.scope,heir.person,.heir,atTime,.yes⟩,
    .noOtherInstruction ⟨grant.key.scope,"Die konkrete Klausel enthält keine abweichende Beschwer",.yes⟩⟩

def declaration (choice : Choice) (id : String) (issued received : Tick) : Declaration := {
  key := grant.key
  id
  actor := anna.beneficiary.id
  to := heir.person
  choice
  extent := .whole
  authority := .original .yes
  uttered := .at issued
  received := .at received
  legalReceiptOfThisDeclaration := .yes
  condition := .no
  term := .no
  otherLegallyRelevantRequirements := .yes
  bearerAtReceipt := some (allocated received) }

def act (choice : Choice) (id : String := "Wahl W17") (issued : Tick := 211) (received : Tick := 220) : Facts :=
  ⟨grant,declaration choice id issued received,some ⟨grant.key,id,received,[],.yes⟩,none,none⟩

def legatee : CompulsoryShareElections.Legatee := ⟨anna,grant,.unknown⟩

def notice : CompulsoryShareElections.RequestFile :=
  let request : CompulsoryShareElections.LegacyRequest :=
    ⟨grant.key,allocated 211,anna.beneficiary.id,⟨"Aufforderung P17",211,.yes⟩,
      ⟨"Zugang des Aufforderns P20",215,.yes⟩,.yes,.yes,.yes⟩
  ⟨request,⟨grant.key,request.issued.name,request.received.name,215,295,.yes⟩,
    ⟨grant.key,request.issued.name,295,.yes⟩⟩

end GermanLegalLean.Examples.CompulsoryShareBurdenElectionFixtures
