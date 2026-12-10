import GermanLegalLean.Statutes.BGB.SmallBearerInstruments

namespace GermanLegalLean.BGB.SmallBearerInstrumentCases

open BearerDebtInstruments BearerDebtPerformance SmallBearerInstruments

private def key : Key := ⟨"Wertmarke U76","Maja","Leistung aus Marke U76"⟩
private def event (name : String) (time : Tick) : PerformanceBreach.Occurrence := ⟨name,time,.yes⟩
private def token : Artifact :=
  ⟨key,.token,event "Herstellung der Marke U76" 5,.money "EUR",.found 12,.yes,.yes,.yes,.yes,.yes⟩
private def issued : Circulation := ⟨key,event "Ausgabe der Werteinheit U76" 10,.withWill .yes,.yes,.unknown⟩
private def stolen : Circulation :=
  {issued with route := .withoutWill .theft (event "Entwendung der Marke U76" 7) .yes .unknown}
private def lost : Circulation :=
  {issued with route := .withoutWill .loss (event "Abhandenkommen der Marke U76" 8) .yes .unknown}
private def later : IssuerEvent := ⟨key,key.issuer,.lossOfCapacity,event "Spätere Geschäftsunfähigkeit" 9,.yes,.unknown,.unknown⟩
private def holder (atTime : Tick) (entitled : Evidence := .yes) : Holding := ⟨key,"Emine",atTime,.yes,entitled⟩
private def asOf : Tick := 60
private def pay : Redemption := ⟨key,key.issuer,holder 38 .no,event "Auszahlung aus der Werteinheit" 38,
  .money "EUR",.found 400,.found 750,.yes,.yes,.unknown⟩
private def tender : Redelivery := ⟨key,holder 35,key.issuer,event "Konkretes Angebot der Werteinheit" 35,
  .tender,.yes,.yes,.yes,.unknown⟩
private def surrender : Redelivery := {tender with
  kind := .actual
  deliveredFrom := holder 35 .no
  act.name := "Tatsächliche Aushändigung der Werteinheit"}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

theorem actual_circulation_and_the_type_or_implication_of_the_bearer_promise_are_separate_conditions :
    (token.holderMayClaim issued (holder asOf) asOf).established ∧
    (token.holderMayClaim stolen (holder asOf) asOf).established ∧
    (token.involuntary lost asOf).established ∧
    (token.holderMayClaim {stolen with actuallyPutIntoCirculation := .no} (holder asOf) asOf).established false ∧
    ({token with kind := .other}.holderMayClaim issued (holder asOf) asOf).established false ∧
    ({token with creditorNotNamedInArtifact := .no}.holderMayClaim issued (holder asOf) asOf).established false ∧
    openGuard ({token with circumstancesConveyPromiseToBearer := .unknown}.holderMayClaim issued (holder asOf) asOf) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem later_incapacity_or_death_in_the_documented_interval_does_not_invalidate_the_promise :
    (token.stillValidAfterChange issued later asOf).established ∧
    (token.stillValidAfterChange stolen {later with change := .death} asOf).established ∧
    (token.stillValidAfterChange issued {later with act.atTime := 4} asOf).established false ∧
    openGuard (token.stillValidAfterChange issued {later with act.atTime := 10} asOf) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem actual_performance_to_a_holder_reduces_the_specific_debt_independently_of_disposal_authority :
    (token.holderMayClaim issued (holder asOf .no) asOf).established false ∧
    (token.discharge issued pay asOf).2 = some 400 ∧
    (token.discharge issued {pay with outstandingBeforeThisPayment := .found 275} asOf).2 = some 275 ∧
    (token.discharge issued {pay with payee.possessesOriginal := .no} asOf).2 = none ∧
    (token.discharge issued {pay with performed.established := .no} asOf).2 = none ∧
    (token.dischargeBasis issued {pay with amount := .unknown} asOf).established ∧
    (token.discharge issued {pay with amount := .unknown} asOf).2 = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem a_defect_in_issue_may_be_raised_whereas_the_separate_absence_of_will_does_not_defeat_valid_circulation :
    ({token with issuerActionsProperlyAttributedWhenPrepared := .no}.defence issued
      (.issueValidity token.prepared.name .yes) (holder asOf) asOf).established ∧
    (token.defence stolen (.onlyAbsentVoluntaryRelease .yes) (holder asOf) asOf).established false ∧
    (token.defence issued (.instrumentTerms key .yes) (holder asOf) asOf).established ∧
    (token.defence issued (.immediateAgainstHolder key key.issuer "Emine" "Fälligkeitsabrede zur konkreten Marke" .yes)
      (holder asOf) asOf).established ∧
    (token.defence issued (.outsideTheseBases .yes) (holder asOf) asOf).established false := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem a_proper_offer_conditions_the_duty_and_actual_surrender_transfers_the_document :
    (token.againstSurrender issued tender asOf).established ∧
    (token.againstSurrender issued surrender asOf).established false ∧
    (token.acquiresDocument issued tender asOf).established false ∧
    (token.acquiresDocument issued surrender asOf).established ∧
    (token.acquiresDocument issued {surrender with actualHandoverOrProperConcurrentOffer := .no} asOf).established false := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

private def casePrefix := "807-artifact-"
private def finding (name source text : String) (guard : Guard) : Branch String :=
  ⟨casePrefix ++ name,[source],key.promise,text,guard,none⟩

private def ordinaryObjection : Objection := .instrumentTerms key .yes
private def examine (id story : String) (artifact : Artifact := token) (circulation : Circulation := issued)
    (bearer : Holding := holder asOf) (payment : Redemption := pay)
    (handover : Redelivery := tender) (change : IssuerEvent := later) (defence : Objection := ordinaryObjection) : PackageCase :=
  let (paid,amount) := artifact.discharge circulation payment asOf
  ⟨casePrefix ++ id,story,[
    finding "claim" SmallBearerInstruments.claimSource "Der verfügungsberechtigte Inhaber kann die konkret versprochene Leistung verlangen."
      (artifact.holderMayClaim circulation bearer asOf),
    finding "payment-basis" SmallBearerInstruments.dischargeSource
      "Die tatsächlich bewirkte Leistung an den Inhaber wirkt auf die noch offene Schuld."
      (artifact.dischargeBasis circulation payment asOf),
    finding "payment" SmallBearerInstruments.dischargeSource
      (amount.elim "Der Umfang der Befreiung bleibt offen." (fun n => s!"Die nachgewiesene Leistung befreit im Umfang von {n} Cent.")) paid,
    finding "circulation" SmallBearerInstruments.involuntarySource "Die wirksame Bindung folgt auch auf das konkret belegte unfreiwillige Inverkehrgelangen."
      (artifact.involuntary circulation asOf),
    finding "later-change" laterChangeSource "Der spätere Tod oder die spätere Geschäftsunfähigkeit lässt die vorher entstandene Grundlage der Bindung bestehen."
      (artifact.stillValidAfterChange circulation change asOf),
    finding "defence" SmallBearerInstruments.defenceSource "Die geprüfte Einwendung gehört zu einer für diese Urkunde zulässigen Kategorie."
      (artifact.defence circulation defence bearer asOf),
    finding "tender" surrenderSource "Der belegte ordnungsgemäße Rückgabevorgang trägt die Zahlungspflicht Zug um Zug."
      (artifact.againstSurrender circulation handover asOf),
    finding "ownership" ownershipSource "Der Aussteller erwirbt mit der tatsächlichen Aushändigung das Eigentum an der bezeichneten Urkunde."
      (artifact.acquiresDocument circulation handover asOf)
  ],some asOf,[],[]⟩

def package : Package := ⟨"small-bearer-instruments","Karten, Marken und ähnliche Urkunden nach § 807 BGB",[
  examine "token" "Eine Werteinheit ohne bezeichneten Gläubiger begründet nach den Ausgabeumständen ein Versprechen an ihren Inhaber.",
  examine "stolen" "Die Marke gelangt durch Diebstahl ohne Ausgabewillen des Ausstellers in den Verkehr."
    (circulation := stolen) (defence := .onlyAbsentVoluntaryRelease .yes),
  examine "never-circulated" "Die Marke ist hergestellt. Ein Inverkehrgelangen ist ausdrücklich ausgeschlossen."
    (circulation := {stolen with actuallyPutIntoCirculation := .no}),
  examine "named-creditor" "Die Urkunde nennt einen Gläubiger." (artifact := {token with creditorNotNamedInArtifact := .no}),
  examine "unknown-promise" "Ob aus den Umständen ein Leistungsversprechen folgt, ist noch offen."
    (artifact := {token with circumstancesConveyPromiseToBearer := .unknown}),
  examine "paid-without-authority" "400 Cent werden dem Inhaber ohne Verfügungsberechtigung tatsächlich ausgezahlt."
    (bearer := holder asOf .no),
  examine "claimed-payment-only" "Eine Auszahlung wird behauptet. Die Bewirkung ist ausdrücklich widerlegt."
    (payment := {pay with performed.established := .no}),
  examine "proved-payment-unknown-amount" "Die tatsächliche Auszahlung an den Inhaber ist bestätigt, ihre Höhe bleibt offen."
    (payment := {pay with amount := .unknown}),
  examine "late-event" "Der Aussteller wird nach Herstellung und vor dem tatsächlichen Umlauf geschäftsunfähig.",
  examine "wrong-order" "Der festgestellte Zustand trat bereits vor Herstellung der Werteinheit ein."
    (change := {later with act.atTime := 4}),
  examine "unrelated-defence" "Der Einwendungsgrund liegt nach rechtlich geprüfter Einordnung außerhalb der erfassten Kategorien."
    (defence := .outsideTheseBases .yes),
  examine "actual-surrender" "Die Marke wird durch den Inhaber ohne Verfügungsberechtigung tatsächlich ausgehändigt."
    (handover := surrender)
]⟩

end GermanLegalLean.BGB.SmallBearerInstrumentCases
