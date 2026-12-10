import GermanLegalLean.Statutes.BGB.TestamentaryLegacyShips

namespace GermanLegalLean.BGB.TestamentaryLegacyShips.Cases

open TestamentaryDesignations (Evaluation Gift Will)
open InheritanceAcceptance (Observed)
open TestamentaryLegacyAllocation (Legacy Scope)
open TestamentaryLegacyObjectExtent (Interpretation Issue Reading)
open TestamentaryLegacyObjectExtent.MortgageSatisfaction (AmountKey ThirdRecovery)
open MortgageEstablishmentAndScope (Money)
open Std.Internal (Rat mkRat)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

private def opening (id : String) (kind : RegisterKind) (creditor : String := "Bank R")
    (debtor : String := "Erblasserin Anke") : Opening :=
  let evaluation : Evaluation := ⟨id, "Geprüfter Vermächtnisfall zur archivierten BGB-Fassung", 900, .yes⟩
  let will : Will := ⟨evaluation, "Testament T9", "Erblasserin Anke", Observed.at 70⟩
  let gift : Gift := ⟨will, "Klausel V11", "Nachlass Anke", 100, .yes, .yes, .unknown, .unknown⟩
  let legacy : Legacy := ⟨⟨gift, "Objekt Albatros", "Ganzes Schiff oder Schiffsbauwerk", .yes⟩, .yes⟩
  let craft : CraftKey := ⟨legacy.scope.key.benefit, "Amtsgericht Hafenstadt", "Registerblatt 471", kind⟩
  ⟨legacy, ⟨craft, 100, .yes⟩, ⟨⟨craft, "Schiffshypothek R1", "Gesicherte Schuld K7", creditor, debtor⟩, 100, .yes, .yes⟩, .yes⟩

private def readIn (o : Opening) (issue : Issue) (target : String)
    (result : Interpretation := .statutoryDoubt) : Reading :=
  ⟨o.scope.key, issue, target, o.scope.asOf, result, .yes⟩

private def own (id : String) (result : Interpretation) (kind : RegisterKind := .sea) : OwnHypothec :=
  let o := opening id kind "Erblasserin Anke" "Schuldnerin Clara"
  ⟨{o with belongsToEstate := .no}, .yes, readIn o .testatorLandCharge o.link.mortgage result⟩

private def eur (n : Nat) : Money := ⟨n, "EUR"⟩

private def registeredTransfer (o : Opening) : TitleEntry :=
  ⟨o.craft, "Vermächtnisnehmerin Lea", ⟨"Eintragung des Eigentumsübergangs", 340, .yes⟩, .yes⟩

private def transfer (o : Opening) : Title :=
  let agreement : Event := ⟨"Wirksame dingliche Einigung", 290, .yes⟩
  let entry := registeredTransfer o
  let actual : Event := match o.craft.kind with
    | .inland | .construction => entry.entryAct
    | _ => agreement
  let record := match o.craft.kind with
    | .inland | .construction => some entry
    | _ => none
  ⟨o.security.key, "Vermächtnisnehmerin Lea", actual, agreement, .yes, .yes, record⟩

private def valueWithRanks (key : ValueKey) (gross senior junior : Nat) : Valuation :=
  ⟨key, eur gross, .yes,
    [⟨key, "Vorrangiges Recht VP", .senior, .yes, some (eur senior), .yes⟩,
     ⟨key, "Nachrangiges Recht NP", .sameOrJunior, .yes, some (eur junior), .yes⟩], .yes⟩

private def review (id : String) (kind : RegisterKind := .sea) (debt : Nat := 70000)
    (debtOnBehalf : Bool := false) : Review :=
  let o := opening id kind "Bank R" (if debtOnBehalf then "Schuldnerin Clara" else "Erblasserin Anke")
  let t := transfer o
  let heir := "Erbe Finn"
  let basis := if debtOnBehalf then
    TestamentaryLegacyObjectExtent.MortgageSatisfaction.DebtBasis.testatorOwesSatisfactionTowardDebtor .yes
    else .owedByTestator .yes
  let p : Premises := ⟨o, heir, t.recipient, ⟨o.scope.key, heir, .heir, t.effect.time, .yes⟩,
    ⟨o.scope.key, t.recipient, .legatee, t.effect.time, .yes⟩, .ordinary .yes, basis,
    readIn o .satisfyMortgage o.link.mortgage, some t⟩
  let key : AmountKey := ⟨o.link, t.effect.id, t.effect.time⟩
  ⟨p, some ⟨key, eur debt, .yes⟩, some {o.security with time := t.effect.time},
    some (valueWithRanks ⟨key, o.craft, o.link.mortgage⟩ 60000 20000 30000),
    .noneAfterReview key o.scope.asOf .yes, none, .single key .yes⟩

private def withRecovery (r : Review) (n : Nat) : Review :=
  let p := r.premises
  let o := p.opening
  let party := "Drittverpflichtete Hedda"
  match p.amountKey with
  | some key => {r with
      recovery := .obligated ⟨key, p.heir, party, o.scope.asOf, .yes, some (eur n), .yes⟩,
      recoveryReading := some (readIn o .thirdRecovery party)}
  | none => r

private def groupOf (r : Review) : Option Group := do
  let key ← r.premises.amountKey
  let opening := r.premises.opening
  let next : CraftKey := ⟨"Frachtschiff Nachtigall", "Amtsgericht Elbufer", "Registerblatt 789", .inland⟩
  let selected : GroupMember := ⟨opening.registration, opening.link.mortgage,
    valueWithRanks ⟨key, opening.craft, opening.link.mortgage⟩ 45000 15000 30000, .yes, .yes⟩
  let other : GroupMember := ⟨⟨next, opening.scope.key.fall, .yes⟩, "Schiffshypothek der Nachtigall R2",
    valueWithRanks ⟨key, next, "Schiffshypothek der Nachtigall R2"⟩ 110000 20000 40000, .yes, .yes⟩
  let group := "Gesamtschiffshypothek GS9"
  pure ⟨group, key, [selected, other], .yes, readIn opening .groupShare group⟩

private def asGroup (r : Review) : Review :=
  {r with individualValuation := none, collateral := (groupOf r).map Collateral.joint |>.getD .unknown}

private def duplicatedGroup (r : Review) : Review :=
  {r with individualValuation := none, collateral := (groupOf r).map (fun g => Collateral.joint {g with members := g.members.take 1 ++ g.members})
    |>.getD .unknown}

private def changeOtherValue (r : Review) (edit : Valuation → Valuation) : Review :=
  let target := r.premises.opening.craft
  let group := groupOf r |>.map fun group => Collateral.joint {group with
    members := group.members.map fun member => if member.registrationAtOpening.key == target then member
      else {member with value := edit member.value}}
  {r with individualValuation := none, collateral := group.getD .unknown}

private def incompleteOtherValue (r : Review) : Review :=
  changeOtherValue r fun v => {v with valueAssessedAtAcquisition := .unknown}

private def wrongMortgageOnOtherCraft (r : Review) : Review :=
  changeOtherValue r fun v => valueWithRanks {v.key with relativeTo := "Andere Hypothek B12"} 110000 30000 40000

private def twoOpposingTargetValues (r : Review) : Review :=
  {asGroup r with individualValuation := r.individualValuation}

private def maximum (r : Review) : Review := {r with premises.form := .maximum .yes}
private def unfinished (r : Review) : Review := {r with premises.title := r.premises.title.map fun t => {t with entry := none}}
private def prematurelyDated (r : Review) : Review :=
  {r with premises.title := r.premises.title.map fun t => {t with effect := t.agreement}}
private def unknownRank (r : Review) : Review :=
  {r with individualValuation := r.individualValuation.map fun v => {v with
    ranking := v.ranking.map fun row => if row.rank == .senior then {row with rank := .unknown} else row}}
private def alienValue (r : Review) : Review :=
  {r with individualValuation := r.individualValuation.map fun v => {v with key.craft.craft := "Fremdes Schiff"}}
private def wronglyStampedValue (r : Review) : Review :=
  {r with individualValuation := r.individualValuation.map fun v => {v with key.acquisition.atTime := 100}}
private def notRegistered (f : OwnHypothec) : OwnHypothec :=
  {f with opening.registration.lawfulCurrentEntry := .no}

private def supportedAt (r : Review) (finding : String) : Option Tick :=
  (r.findings.find? (·.id == finding)).bind (·.eventAt)

private def containsDispute (r : Review) (finding : String) : Bool :=
  ((r.findings.find? (·.id == finding)).map (fun row => row.guard.gaps.any (·.evidence == .disputed))).getD false

theorem expressly_determined_own_hypothec_requires_the_actual_right_and_registration :
    ((own "proof-own" .sameOutcome).included.established = true) ∧
    ((own "proof-excluded" .differentOutcome).excluded.established = true) ∧
    ((own "proof-doubt" .statutoryDoubt).included.established = false) ∧
    ((own "proof-doubt" .statutoryDoubt).excluded.established = false) ∧
    ({own "proof-proof-of-title" .sameOutcome with actualRightHeldByTestator := .unknown}.included.established = false) ∧
    ((notRegistered (own "proof-unregistered" .sameOutcome)).included.established false = true) := by decide +kernel

theorem actual_sea_inland_and_construction_title_are_distinct_valuation_times :
    supportedAt (review "proof-sea" .sea) "2168a-actual-title-determines-value-time" = some 290 ∧
    supportedAt (review "proof-inland" .inland) "2168a-actual-title-determines-value-time" = some 340 ∧
    supportedAt (review "proof-work" .construction) "2168a-actual-title-determines-value-time" = some 340 ∧
    (unfinished (review "proof-transfer-unrecorded" .construction)).amount = none ∧
    (prematurelyDated (review "proof-early-title" .inland)).premises.acquired.established false = true ∧
    (wronglyStampedValue (review "proof-chosen-value-time" .construction)).amount = none := by decide +kernel

theorem only_senior_burdens_and_specific_value_positions_affect_the_figure :
    (review "proof-senior").amount = some (mkRat 40000 1) ∧
    (review "proof-alternative-debt" .sea 70000 true).amount = some (mkRat 40000 1) ∧
    (unknownRank (review "proof-unknown-rank")).amount = none ∧
    (alienValue (review "proof-other-craft")).amount = none ∧
    ({review "proof-missing-live" with securityAtAcquisition := none}.amount = none) := by decide +kernel

theorem precisely_recoverable_third_party_amount_and_maximum_are_independent :
    (withRecovery (review "proof-recovery") 50000).amount = some (mkRat 20000 1) ∧
    (withRecovery (review "proof-recovery-zero") 70000).amount = some 0 ∧
    (maximum (withRecovery (review "proof-maximum") 50000)).amount = none ∧
    (maximum (review "proof-maximum-status")).premises.maximum.established = true ∧
    ({own "proof-distinct-inclusion" .sameOutcome with actualRightHeldByTestator := .yes}.included.established = true) := by decide +kernel

theorem same_group_uses_the_full_rank_adjusted_portfolio_and_rejects_double_counting :
    (asGroup (review "proof-group" .sea 90000)).amount = some (mkRat 22500 1) ∧
    (duplicatedGroup (review "proof-duplicate-group" .sea 90000)).amount = none ∧
    containsDispute (duplicatedGroup (review "proof-duplicate-group" .sea 90000))
      "2168a-shared-hypothec-uses-proportional-limit" = true := by decide +kernel

theorem benchmark_other_craft_against_the_qualified_hypothec_and_keep_only_proved_figures :
    (wrongMortgageOnOtherCraft (review "proof-alien-ranking" .sea 90000)).amount = none ∧
    supportedAt (incompleteOtherValue (review "proof-open-other-member" .sea 90000))
      "2168a-value-after-senior-burdens" = some 290 ∧
    supportedAt (incompleteOtherValue (review "proof-open-other-member" .sea 90000))
      "2168a-shared-hypothec-uses-proportional-limit" = none ∧
    containsDispute (twoOpposingTargetValues (review "proof-opposed-valuation" .sea 90000))
      "2168a-value-after-senior-burdens" = true ∧
    (twoOpposingTargetValues (review "proof-opposed-valuation" .sea 90000)).amount = none := by decide +kernel

theorem fully_recoverable_amount_establishes_zero_even_if_rank_is_open :
    let r := unknownRank (withRecovery (review "proof-zero-despite-open-rank") 70000)
    r.amount = none ∧ supportedAt r "2168a-calculated-limit-zero" = some 290 ∧
    supportedAt r "2168a-value-after-senior-burdens" = none := by decide +kernel

theorem foreign_registration_leaves_the_identified_equivalence_open :
    let exposed := own "proof-foreign-registration" .sameOutcome .foreign
    exposed.included.established = false ∧ exposed.included.established false = false := by decide +kernel

private def demonstration (r : Review) (description : String) (extra : List String := []) : PackageCase :=
  ⟨r.premises.opening.scope.key.caseId, description, r.findings, some r.premises.opening.scope.asOf, [], extra⟩

private def ownCase (r : OwnHypothec) (description : String) : PackageCase :=
  ⟨r.opening.scope.key.caseId, description, r.findings, some r.opening.scope.asOf, [],
    ["Prüfung der Rechtsinhaberschaft und der eigenständigen Auslegung dieses Vermächtnisses."]⟩

def catalog : List PackageCase := [
  ownCase (own "V2168a-eigene-hypothek-mitvermacht" .sameOutcome)
    "Auslegung der belegten eigenen Schiffshypothek führt zur Mitvermächtniswirkung. Das Schiff ist hier kein Nachlassgegenstand.",
  ownCase (own "V2168a-eigene-hypothek-ausgeschlossen" .differentOutcome)
    "Die einschlägigen Umstände schließen die eigene Schiffshypothek aus dem Vermächtnis aus.",
  ownCase (own "V2168a-eigene-hypothek-auslegung-offen" .statutoryDoubt)
    "Der Auslegungszweifel lässt die Reichweite offen.",
  ownCase (notRegistered (own "V2168a-registrierung-widerlegt" .sameOutcome))
    "Die einschlägige Eintragung ist ausdrücklich widerlegt.",
  ownCase (own "V2168a-auslaendisches-register-offen" .sameOutcome .foreign)
    "Die Sache ist in einem ausländischen Register eingetragen. Die anwendbare rechtliche Zuordnung bleibt offen.",
  ownCase {own "V2168a-registrierung-und-offene-rechtsinhaberschaft" .sameOutcome with actualRightHeldByTestator := .unknown}
    "Registerbezug ist belegt. Die tatsächliche Rechtsinhaberschaft beim Erbfall bleibt offen.",
  demonstration (review "V2168a-seeschiff-rangabzug" .sea)
    "Das Seeschiff geht mit der wirksamen Einigung über. Von 60.000 Euro Wert gehen 20.000 Euro vorrangige Last ab.",
  demonstration (review "V2168a-binnenschiff-eintragung" .inland)
    "Beim Binnenschiff ist die Einigung bei t=290 belegt. Die Eintragung bei t=340 bestimmt den späteren Eigentumserwerb.",
  demonstration (review "V2168a-schiffsbauwerk-eintragung" .construction 70000 true)
    "Ein Schiffsbauwerk mit wirksamer Schiffshypothek wird dem Vermächtnisnehmer bei t=340 im Register zugeordnet. Der Erblasser war der Schuldnerin gegenüber zur Berichtigung verpflichtet.",
  demonstration (unfinished (review "V2168a-schiffsbauwerk-eintragung-offen" .construction))
    "Für das registrierte Bauwerk fehlt die konkrete Eintragung des Eigentumsübergangs.",
  demonstration (prematurelyDated (review "V2168a-binnenschiff-vorzeitige-wertakte" .inland))
    "Die Bewertung setzt den Eigentumsübergang mit der Einigung gleich, obwohl die nachgewiesene Eintragung später erfolgte.",
  demonstration (wronglyStampedValue (review "V2168a-schiffsbauwerk-wert-am-erbfall" .construction))
    "Die Wertakte bezieht sich auf den Erbfall. Der spätere gesetzliche Wertzeitpunkt ist unabhängig belegt.",
  demonstration (withRecovery (review "V2168a-drittberichtigung-begrenzt") 50000)
    "Der Erbe kann 50.000 Euro der 70.000 Euro gesicherten Schuld von einem konkret verpflichteten Dritten erlangen.",
  demonstration (withRecovery (review "V2168a-drittberichtigung-deckt-alles") 70000)
    "Die ganze gesicherte Forderung kann vom Dritten erlangt werden. Die Obergrenze beträgt null.",
  demonstration (unknownRank (withRecovery (review "V2168a-nullobergrenze-trotz-offenem-rang") 70000))
    "Die Drittberichtigung deckt die ganze Schuld. Der Einzelwert bleibt wegen offenem Rang ungeklärt.",
  demonstration (maximum (review "V2168a-hoechstbetrag-ausgeschlossen"))
    "Die geprüfte Schiffshypothek ist eine Höchstbetragsschiffshypothek.",
  demonstration (unknownRank (review "V2168a-vorrang-offen"))
    "Der relative Vorrang der bezeichneten Last bleibt offen.",
  demonstration (alienValue (review "V2168a-fremder-gegenstand"))
    "Ein ermittelter Wert gehört zu einem anderen Schiff.",
  demonstration (asGroup (review "V2168a-gesamtschiffshypothek-quote" .sea 90000))
    "Rangbereinigte Werte von 30.000 und 90.000 Euro ergeben ein Viertel der gesicherten 90.000 Euro.",
  demonstration (incompleteOtherValue (review "V2168a-gesamtschiffshypothek-offener-zweitwert" .sea 90000))
    "Der Wert und Rangabzug des vermachten Schiffs sind festgestellt. Der Vergleichswert eines anderen Schiffs fehlt.",
  demonstration (wrongMortgageOnOtherCraft (review "V2168a-gesamtschiffshypothek-fremde-rangakte" .sea 90000))
    "Rang und Wert des anderen Schiffs wurden im Verhältnis zu einer anderen Hypothek ermittelt.",
  demonstration (twoOpposingTargetValues (review "V2168a-widersprechende-wertakten" .sea 90000))
    "Zwei bestätigte Wertakten geben für den vermachten Gegenstand beim selben Eigentumsübergang unterschiedliche Beträge an.",
  demonstration (duplicatedGroup (review "V2168a-gesamtschiffshypothek-doppeltes-objekt" .sea 90000))
    "Dieselbe Schiffseintragung wird zweimal im Gruppeninventar berücksichtigt. Das Modell meldet den Widerspruch."
]

end GermanLegalLean.BGB.TestamentaryLegacyShips.Cases

namespace GermanLegalLean.BGB.TestamentaryLegacyShipsCases

def package : Package := ⟨"testamentary-legacy-ships", "Vermachte Schiffe, Schiffsbauwerke und Schiffshypotheken", TestamentaryLegacyShips.Cases.catalog⟩

end GermanLegalLean.BGB.TestamentaryLegacyShipsCases
