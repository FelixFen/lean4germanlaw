import GermanLegalLean.Statutes.BGB.FractionalCommunityTransactions

namespace GermanLegalLean.Verification.IndependentFractionalShareIdentity

open GermanLegalLean.BGB

open FractionalCommunity FractionalCommunityManagement FractionalCommunityTransactions
open OwnershipProtectionAndCoownership
open Obligations (Datum)
open PerformanceBreach (Occurrence)
open Std.Internal (Rat mkRat)

private def right : CommunityKey := ⟨"Gemeinschaftliches Eigentumsrecht P47", "Grundbuchblatt im konkreten Grundstück X22"⟩
private def a := "Teilhaberin Amelie Faust"
private def b := "Teilhaber Johann Berning"
private def c := "Teilhaberin Mahin Großmann"
private def replacement := "Besonders nachfolgende Erwerberin Yvonne Ali"
private def roster : Community := ⟨right,800,[a,b,c],.jointlyHeldRight .yes,.yes⟩
private def applicable (kind : CommunityIssue) : StatutoryReview := ⟨right,800,kind,.no,""⟩

private def openIssue (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.premises.any (·.evidence == Evidence.disputed)

private def parcel : Possession.Thing := ⟨right.subject,.land⟩
private def representedShare := "Besonders übergegangener Bruchteil Stall S8"
private def older : FractionalOwnership := ⟨parcel,[⟨representedShare,a,.yes⟩,⟨"Andere Quote B19",b,.yes⟩,⟨"Andere Quote C86",c,.yes⟩],760,.yes,.yes⟩
private def later : FractionalOwnership := ⟨parcel,[⟨representedShare,replacement,.yes⟩,⟨"Andere Quote B19",b,.yes⟩,⟨"Andere Quote C86",c,.yes⟩],800,.yes,.yes⟩
private def beforeSale : Community := ⟨right,760,[a,b,c],.coownership older,.yes⟩
private def afterSale : Community := ⟨right,800,[replacement,b,c],.coownership later,.yes⟩
private def act : Occurrence := ⟨"Wirklich eingetretener Austausch des Anteils",780,.yes⟩
private def actualAgreement : Occurrence := ⟨"Ein konkreter Vertragsakt zu beiden Grundstücksklauseln",740,.yes⟩
private def actualTitle : ShareSuccession := ⟨older,800,parcel.id,representedShare,a,replacement,act,.particular,.yes⟩
private def validEntry : ShareRegistryEntry := ⟨⟨"Tatsächlich eingetragene Anteilsbelastung E68",768,.yes⟩,parcel.id,representedShare,
  .shareBurden actualAgreement.name,.yes⟩
private def landTerm : CoownerTerm := ⟨actualTitle,actualAgreement,parcel.id,representedShare,.administrationOrUse,.yes,.yes,.unlimited,⟨some validEntry,.yes⟩⟩
private def validTransition : ManagementSuccession := ⟨beforeSale,afterSale,a,replacement,representedShare,act,.particular,.yes,
  actualAgreement,right,.yes,.yes,.unlimited,.coownedLand landTerm⟩
private def otherClause := {validTransition with estateConnection := .coownedLand {landTerm with kind := .exclusionPermanently}}
private def noEntry := {validTransition with estateConnection := .coownedLand {landTerm with registry := ⟨none,.yes⟩}}
private def oldRegime := {(applicable .succession) with atTime := 760}
private def succession (file : ManagementSuccession) (direction : EffectDirection) : Guard :=
  file.effect oldRegime (applicable .succession) direction


private def disposePart : ShareDisposition := ⟨right,800,a,"Tatsächlich nur den eigenen Anteil bezeichnende Verfügung",representedShare,.yes⟩
private def allJoin (party : String) (effect : Evidence) : DispositionParticipation := ⟨right,"Verfügung Gesamtobjekt N91",party,800,effect⟩
private def disposeWhole : WholeDisposition := ⟨right,"Verfügung Gesamtobjekt N91",800,[allJoin a .yes,allJoin b .yes,allJoin c .yes]⟩

private def mismatchedShare := {validTransition with retainedShare := "Andere Quote B19"}
private def adjudicatedTogether := {older with owners := older.owners ++ [OwnershipShare.mk representedShare b .yes]}
private def fromContradictoryRegister := {validTransition with previous.title := .coownership adjudicatedTogether}
private def disposeAtEarlier := {disposePart with atTime := 760}
private def earlierDisposal := {(applicable .disposal) with atTime := 760}
private def seizedByDifferentOwner := {disposeAtEarlier with affectedShare := "Andere Quote B19"}
private def fightingNumbers := {disposeWhole with participants := disposeWhole.participants ++ [allJoin a .no]}

theorem concrete_share_identity_is_required_even_for_favourable_effect_and_conflicting_inputs_stay_open :
    (succession noEntry .forSuccessor).established ∧
    (succession mismatchedShare .forSuccessor).established false ∧
    openIssue (succession fromContradictoryRegister .forSuccessor) ∧
    disputed (succession fromContradictoryRegister .forSuccessor) ∧
    (disposeAtEarlier.authority beforeSale earlierDisposal).established ∧
    (seizedByDifferentOwner.authority beforeSale earlierDisposal).established false ∧
    openIssue (fightingNumbers.authority roster (applicable .disposal)) ∧
    disputed (fightingNumbers.authority roster (applicable .disposal)) :=
  by decide

#print axioms concrete_share_identity_is_required_even_for_favourable_effect_and_conflicting_inputs_stay_open


end GermanLegalLean.Verification.IndependentFractionalShareIdentity
