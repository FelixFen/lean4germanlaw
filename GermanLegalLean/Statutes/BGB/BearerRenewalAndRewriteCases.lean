import GermanLegalLean.Statutes.BGB.BearerRenewalAndRewrite

namespace GermanLegalLean.BGB.BearerRenewalAndRewriteCases

open BearerDebtInstruments BearerRenewalAndRewrite

private def key : Key := ⟨"Haupturkunde K119","Samira","Geldanspruch K119"⟩
private def event (name : String) (time : Tick) : PerformanceBreach.Occurrence := ⟨name,time,.yes⟩
private def paper : Instrument := ⟨key,event "Ausfertigung K119" 3,.mechanicalName .yes,
  .ordinary .yes,.money "EUR",.found 14,.yes,.yes,.yes,.yes⟩
private def issued : Circulation := ⟨key,event "Ausgabe der Haupturkunde" 5,.withWill .yes,.yes,.unknown⟩
private def fresh : SeriesKey := ⟨key,"Erneuerungsschein ER119","Neue Serie 2027 zu K119"⟩
private def series : RenewalSeries := ⟨fresh,.interestCoupon,.yes,.yes⟩
private def holder (time : Tick) (person : String := "Deniz") : Holding := ⟨key,person,time,.yes,.unknown⟩
private def objection : Objection := ⟨fresh,holder 30,event "Widerspruch eingegangen" 30,key.issuer,.yes,.yes⟩
private def issue : IssueReview := ⟨fresh,"Gabriel",event "Vorgesehene Ausgabe K119" 45,
  .renewalCertificateHolder .yes,.planned,.unknown⟩
private def provided : Production := ⟨fresh,holder 48,event "Original zur Ausgabe vorgelegt" 48,key.issuer,.yes,.unknown,.unknown⟩
private def earlyProduction : Production := {provided with
  presenter := holder 24
  presented.atTime := 24
  presentationAndHolderStatusContinuedWhenObjectionBecameEffective := .no}
private def asOf : Tick := 60
private def openGuard (guard : Guard) : Bool := !guard.established && !guard.established false
private def target : RewriteTarget := ⟨key,"Umschreibung K119-U","Deniz",.yes⟩
private def written : RewriteAct := ⟨key,target.changeId,target.desiredName,event "Umschreibung ausgeführt" 58,.issuer key.issuer,.unknown⟩

theorem the_scoped_objection_prohibits_receiving_the_batch_through_the_renewal_certificate :
    (issue.prohibited series paper issued objection asOf).established ∧
    (issue.actuallyViolated series paper issued objection asOf).established false ∧
    ({issue with stage := .performed}.actuallyViolated series paper issued objection asOf).established ∧
    ({issue with proposesOrIssues.atTime := 25}.prohibited series paper issued objection asOf).established false ∧
    openGuard ({issue with proposesOrIssues.atTime := 30}.prohibited series paper issued objection asOf) ∧
    (issue.prohibited {series with kind := .profitShareCoupon} paper issued objection asOf).established false ∧
    (issue.prohibited {series with kind := .annuityCoupon} paper issued objection asOf).established := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem proof_of_production_changes_the_capacity_and_preserves_the_distinct_delivery_duty :
    (provided.newCouponsOwed series paper issued objection asOf).established ∧
    (({issue with destination := provided.presenter.holder,capacity := .renewalCertificateHolder .yes}).prohibited
      series paper issued objection asOf).established ∧
    (({issue with destination := provided.presenter.holder,capacity := .uponProductionOfBond}).prohibited
      series paper issued objection asOf).established false ∧
    ({provided with actualOriginalProducedForThisSeries := .no}.newCouponsOwed series paper issued objection asOf).established false ∧
    (earlyProduction.newCouponsOwed series paper issued objection asOf).established false ∧
    (({earlyProduction with presentationAndHolderStatusContinuedWhenObjectionBecameEffective := .yes}).newCouponsOwed
      series paper issued objection asOf).established ∧
    openGuard (provided.newCouponsOwed series paper issued {objection with effectivelyReceived := .unknown} asOf) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem the_issuers_exclusive_act_and_the_absence_of_a_duty_under_806_coexist :
    (written.byIssuer target paper issued asOf).established ∧
    ({written with actor := .unaffiliated "Dritte Person" .yes}.byIssuer target paper issued asOf).established false ∧
    ({written with actor := .attributableAgent "Vertretung des Ausstellers" key.issuer .yes}.byIssuer target paper issued asOf).established ∧
    openGuard (({written with actor := .attributableAgent "Vertretung des Ausstellers" key.issuer .unknown}).byIssuer
      target paper issued asOf) ∧
    ({written with made.atTime := 4}.byIssuer target paper issued asOf).established false ∧
    (target.noDutyUnder806 paper issued asOf).established ∧
    openGuard ({target with desiredName := ""}.noDutyUnder806 paper issued asOf) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private def casePrefix := "bearer-renewal-"
private def finding (name source text : String) (guard : Guard) : Branch String :=
  ⟨casePrefix ++ name,[source],key.promise,text,guard,none⟩

private def renewalCase (id story : String) (issueReview : IssueReview := issue)
    (production : Production := provided) (opposition : Objection := objection) : PackageCase :=
  ⟨casePrefix ++ id,story,[
    finding "prohibition" prohibitSource "Die Ausgabe an diese Person als Inhaber des Erneuerungsscheins ist untersagt."
      (issueReview.prohibited series paper issued opposition asOf),
    finding "violation" prohibitSource "Der Aussteller hat die untersagte Ausgabe tatsächlich vorgenommen."
      (issueReview.actuallyViolated series paper issued opposition asOf),
    finding "duty" surrenderSource "Die neuen Scheine sind dem Inhaber der Hauptschuldverschreibung bei ihrer tatsächlichen Vorlage auszuhändigen."
      (production.newCouponsOwed series paper issued opposition asOf)
  ],some asOf,[],[]⟩

private def rewriteCase (id story : String) (act : RewriteAct := written) (requested : Evidence := .yes) : PackageCase :=
  ⟨casePrefix ++ id,story,[
    finding "issuer" issuerSource "Die konkrete Umschreibung wurde durch den Aussteller oder ihm rechtlich zurechenbar vorgenommen."
      (act.byIssuer target paper issued asOf),
    finding "duty-806" noDutySource "§ 806 begründet für diese Umschreibung keine Pflicht des Ausstellers."
      (target.noDutyUnder806 paper issued asOf)
  ],some asOf,[⟨"Ein gesonderter Antrag auf Umschreibung ist belegt",requested,.casePremise,[]⟩],
    ["Eine etwaige Pflicht aus einer eigenständigen Verpflichtung ist gesondert zu prüfen."]⟩

def package : Package := ⟨"bearer-renewal-and-rewrite","Erneuerung und Umschreibung nach §§ 805–806 BGB",[
  renewalCase "proposed-renewal" "Nach wirksamem Widerspruch steht die Ausgabe an den Inhaber des Erneuerungsscheins bevor.",
  renewalCase "actual-renewal" "Die Ausgabe an den Inhaber des Erneuerungsscheins ist bereits erfolgt."
    {issue with stage := .performed,proposesOrIssues.name := "Ausgabe an den Inhaber des Erneuerungsscheins"},
  renewalCase "both-roles" "Der Inhaber der Haupturkunde hält zugleich den Erneuerungsschein. Er legt die Haupturkunde zur Ausgabe vor."
    {issue with destination := provided.presenter.holder,capacity := .uponProductionOfBond},
  renewalCase "ambiguous-order" "Eingang des Widerspruchs und Ausgabe sind derselben Zeitmarke zugeordnet. Die Reihenfolge ist offen."
    {issue with proposesOrIssues.atTime := 30},
  renewalCase "no-production" "Die Vorlage der Haupturkunde ist ausdrücklich ausgeschlossen." issue
    {provided with actualOriginalProducedForThisSeries := .no},
  renewalCase "presentation-ended-early" "Die vorgelegte Haupturkunde wurde noch vor dem Widerspruch wieder mitgenommen." issue earlyProduction,
  renewalCase "open-access" "Zugang des Widerspruchs beim Aussteller ist rechtlich ungeklärt." issue provided
    {objection with effectivelyReceived := .unknown},
  rewriteCase "issuer" "Die Ausstellerin nimmt auf Antrag eine Umschreibung auf die namentlich bezeichnete berechtigte Person vor.",
  rewriteCase "issuer-without-request" "Die Ausstellerin nimmt den Umschreibungsakt ohne gesonderten Antrag vor." written .no,
  rewriteCase "before-circulation" "Der Umschreibungsversuch liegt noch vor der Begebung der Inhaberschuldverschreibung."
    {written with made.atTime := 4},
  rewriteCase "different-person" "Eine dritte Person nimmt den Vorgang ohne Zurechnung zur Ausstellerin vor."
    {written with actor := .unaffiliated "Dritte Person" .yes},
  rewriteCase "agent" "Die konkrete Handlung der Vertretung ist der Ausstellerin nachgewiesen zuzurechnen."
    {written with actor := .attributableAgent "Notierte Vertretung" key.issuer .yes},
  rewriteCase "unproved-authority" "Die Vertretungsbefugnis für die genaue Umschreibung ist ungeklärt."
    {written with actor := .attributableAgent "Notierte Vertretung" key.issuer .unknown}
]⟩

end GermanLegalLean.BGB.BearerRenewalAndRewriteCases
