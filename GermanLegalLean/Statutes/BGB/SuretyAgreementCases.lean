import GermanLegalLean.Statutes.BGB.SuretyScopeAndDefences

namespace GermanLegalLean.BGB.SuretyAgreementCases

open SuretyAgreement SuretyScopeAndDefences
open PerformanceBreach (Occurrence)

private def event (name : String) (time : Tick) : Occurrence := ⟨name,time,.yes⟩
private def horizon : Tick := 100
private def debt : PrincipalKey := ⟨"Darlehenshauptschuld G6","Darlehensvertrag P6","Lea","Jonas"⟩
private def key : SuretyKey := ⟨"Bürgschaft G17","Mirja",debt⟩
private def promise : Undertaking := ⟨key,debt.creditor,event "Annahme durch Gläubiger" 20,.existing .yes,.yes,.yes,.yes⟩
private def paperForm : Form.DeclarationFacts :=
  {actualDocument := .yes,handwrittenNameSignature := .yes}
private def statement (forKey : SuretyKey := key) : Declaration :=
  ⟨forKey,forKey.surety,forKey.forDebt.creditor,event ("Ausgestellte Bürgschaftsurkunde " ++ forKey.surety) 10,
    some (.assessed ⟨"Ausgestellte Bürgschaftsurkunde " ++ forKey.surety,forKey.forDebt.creditor,⟨10,16,.yes,.yes⟩,.yes⟩),
    .paper paperForm,.yes⟩
private def written := statement
private def electronically := {written with form := .electronic .yes}
private def privately : CommercialCharacter := .nonCommercial .yes
private def merchant : CommercialCharacter := .commercial key .yes
private def cure : CurePayment := ⟨key,key.surety,key.forDebt.creditor,event "50 Euro auf die Darlehensschuld" 60,
  .found 5000,.yes,.unknown,.unknown⟩
private def actual : Review := ⟨promise,written,privately⟩
private def moreSurety (id : String) : Review :=
  let another : SuretyKey := ⟨id,"Mara",debt⟩
  ⟨{promise with key := another},statement another,privately⟩
private def other := moreSurety "Zweite separate Bürgschaft"
private def unified := moreSurety key.contract
private def shared (second : Review := other) : SharedLiability :=
  ⟨key,second.key,"Beiderseits gedeckter gemeinsamer Schuldteil",.found 52000,.found 30000,.yes⟩

private def openIssue (g : Guard) : Bool := !g.established && !g.established false
private def contested (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)
private def withoutWriting : Review := {actual with declaration := electronically}
private def future : Review := {actual with undertaking.atUndertaking := .future .yes}
private def conditional : Review := {actual with undertaking.atUndertaking := .conditional "Bedingung Geldauszahlung" .yes}

private def base : Component :=
  ⟨debt,"Offener Darlehensbetrag",event "Darlehen rechtswirksam gewährt" 5,.principalBalance,.found 100000,.yes,.yes⟩
private def delayed : Component :=
  ⟨debt,"Verzugsschaden",event "Maßgeblicher Verzug des Hauptschuldners" 45,.causedByDebtorDefault,.found 12000,.yes,.yes⟩
private def extended : Component :=
  ⟨debt,"Später allein vertraglich erhöhter Darlehensbetrag",event "Neue Abrede der ursprünglichen Darlehensparteien" 50,
    .debtorsLaterAgreement debt.debtor .yes .unknown,.found 50000,.yes,.yes⟩
private def noticeCost : Component :=
  ⟨debt,"Kosten der Kündigung",event "Anspruch auf Kündigungskosten" 61,.terminationCost,.found 1000,.yes,.yes⟩
private def collectionCost : Component :=
  ⟨debt,"Darlehensbezogene Rechtsverfolgung",event "Anspruch auf Prozesskosten" 62,.legalRecoveryCost,.found 1500,.yes,.yes⟩
private def ledger : LiabilityLedger :=
  ⟨key,horizon,.yes,[base,delayed,extended,noticeCost,collectionCost],.yes,.unlimitedInThisCalculation .yes⟩
private def limited : LiabilityLedger := {ledger with limits := .agreedCeiling (.found 50000) .yes}
private def defences : Defence :=
  ⟨debt,horizon,"Konkrete bereits begründete Verjährungseinrede",.ordinary .yes,.no⟩
private def heirOnly : Defence := {
  defences with
  label := "Allein beschränkte Haftung der Erbin"
  kind := .heirsLimitedLiability (event "Tod des Darlehensschuldners" 70) .yes
}
private def avoidance : AvoidanceRight := ⟨debt,debt.debtor,debt.relation,horizon,.yes⟩

private def principal : CreditorDefault.Performance :=
  ⟨debt.obligation,"Rückzahlung","Euro",debt.debtor,debt.creditor⟩
private def counter : CreditorDefault.Performance :=
  ⟨"Auszahlungsforderung H5","Gegenanspruch","Euro",debt.creditor,debt.debtor⟩
private def offset : SetOff.Claims := ⟨principal,counter⟩
private def setoff : CreditorSetoff :=
  ⟨⟨"SZ1","Aufrechnung durch den Gläubiger",⟨offset,horizon,.yes,.yes,.yes,.yes,.yes,.no,.no,.yes⟩,
     horizon,.yes,none,none,some ⟨offset,horizon,"Cent",.found 70000,.found 60000,.yes,.unknown⟩⟩,.yes,.yes⟩

set_option maxRecDepth 12500
set_option maxHeartbeats 12500000

theorem written_issue_and_commercial_exception_distinguish_the_parties_the_form_and_actual_access :
    (actual.active horizon).established ∧
    (withoutWriting.active horizon).established false ∧
    (electronicBar promise electronically privately horizon).established ∧
    (validWithoutCure promise electronically merchant horizon).established ∧
    (electronicBar promise electronically merchant horizon).established false ∧
    openIssue (validWithoutCure promise electronically (.commercial {key with surety := "Anderer Bürge"} .yes) horizon) ∧
    contested (validWithoutCure promise
      {written with access := some (.assessed ⟨written.issued.name,written.recipient,⟨12,16,.yes,.yes⟩,.yes⟩)}
      privately horizon) := by decide

theorem a_future_or_conditional_debt_can_be_guaranteed_without_presently_being_enforceable :
    (future.active horizon).established ∧
    (future.undertaking.futureOrConditional horizon).established ∧
    (conditional.undertaking.futureOrConditional horizon).established ∧
    ({ledger with currentlyExists := .no}.amount future horizon).2 = none := by decide

theorem the_concrete_surety_payment_cures_only_the_amount_discharge_proves :
    (cure.extent promise electronically privately horizon).2 = some 5000 ∧
    ({cure with paidBy := debt.debtor}.extent promise electronically privately horizon).2 = none ∧
    ({cure with receivedBy := "Empfangsstelle",authorizedToReceiveForCreditor := .yes}
      |>.extent promise electronically privately horizon).2 = some 5000 ∧
    openIssue ({cure with payment.atTime := promise.accepted.atTime}.extent promise electronically privately horizon).1 ∧
    ({cure with payment.atTime := promise.accepted.atTime,paidAfterUndertakingAtSameTime := .yes}
      |>.extent promise electronically privately horizon).2 = some 5000 := by decide

theorem default_and_cost_items_are_counted_but_a_later_debtors_agreement_does_not_expand_the_suretys_liability :
    let sameMark := {extended with event.atTime := promise.accepted.atTime}
    (ledger.amount actual horizon).2 = some 114500 ∧
    ({ledger with items := [{base with amountCents := .found 70000},delayed,extended,noticeCost,collectionCost]}
      |>.amount actual horizon).2 = some 84500 ∧
    (extended.additionExcluded actual horizon).established ∧
    openIssue (sameMark.additionExcluded actual horizon) ∧
    ({sameMark with kind := .debtorsLaterAgreement debt.debtor .yes .yes}.additionExcluded actual horizon).established ∧
    contested ({ledger with items := [base,base]}.amount actual horizon).1 := by decide

theorem an_individual_waiver_preserves_the_ordinary_defence_but_personal_limited_heir_liability_does_not_extend :
    (defences.available actual horizon).established ∧
    ({defences with debtorWaivedThisDefence := .yes}.survivesDebtorWaiver actual horizon).established ∧
    ({defences with debtorWaivedThisDefence := .unknown}.available actual horizon).established ∧
    (heirOnly.available actual horizon).established false ∧
    (heirOnly.excludedInheritanceBenefit actual horizon).established ∧
    (avoidance.withholds actual horizon).established ∧
    ({avoidance with toAvoid := "Anderer Vertrag"}.withholds actual horizon).established false := by decide

theorem separate_and_joint_agreements_cover_only_the_actual_overlap :
    ((shared other).overlap actual other horizon).2 = some 30000 ∧
    ((shared unified).overlap actual unified horizon).2 = some 30000 ∧
    (({shared other with sameUnderlyingCoveredPart := .no}).overlap actual other horizon).2 = none := by decide

theorem the_creditors_directed_setoff_right_and_the_protected_extent_are_separate :
    (setoff.available actual horizon).established ∧
    ({setoff with reviewed.amounts := none}.available actual horizon).established ∧
    ({setoff with debtorCounterclaimCurrentlyDue := .no}.available actual horizon).established false ∧
    ({setoff with reviewed.current.claims := ⟨counter,principal⟩}.available actual horizon).established false ∧
    ({setoff with amountsCoverTheSameMonetaryPart := .unknown}.protectedExtent limited actual horizon).2 = none ∧
    (setoff.protectedExtent limited actual horizon).2 = some 50000 := by decide

private def prefixId := "surety-"
private def finding (r : Review) (name source result : String) (g : Guard) : Branch String :=
  ⟨prefixId ++ name,[source],r.key.contract ++ " · " ++ r.key.forDebt.obligation,result,g,none⟩

private def agreementCase (id story : String) (r : Review := actual) (payment : CurePayment := cure) : PackageCase :=
  let (healed,amount) := payment.extent r.undertaking r.declaration r.commercial horizon
  ⟨prefixId ++ id,story,[
    finding r "undertaking" promiseSource "Die Bürgschaft ist für die konkret bezeichnete Drittschuld begründet."
      (r.active horizon),
    finding r "future-or-conditioned" futureSource "Die hinreichend bezeichnete künftige oder bedingte Drittschuld kann wirksam gesichert werden."
      (.all [r.active horizon,r.undertaking.futureOrConditional horizon]),
    finding r "written-form" writtenSource "Die Bürgschaft ist im hier geprüften Formbereich wirksam."
      (r.active horizon),
    finding r "barred-electronic-form" electronicSource "Die belegte elektronische Erteilung genügt wegen § 766 Satz 2 nicht."
      (electronicBar r.undertaking r.declaration r.commercial horizon),
    finding r "paid-full-or-partial-cure" cureSource
      (amount.elim "Heilung und ihr konkreter Umfang sind zu prüfen."
        (fun value => s!"Der Formmangel ist für den durch den Bürgen erfüllten Teil von {value} Cent geheilt.")) healed
  ],some horizon,[],[]⟩

private def debtCase (id story : String) (r : Review := actual) (l : LiabilityLedger := ledger)
    (d : Defence := defences) (a : AvoidanceRight := avoidance) (s : CreditorSetoff := setoff)
    (p : Component := extended) (pair : SharedLiability := shared other) (second : Review := other) : PackageCase :=
  let (g,amount) := l.amount r horizon
  let (joint,common) := pair.overlap r second horizon
  let (right,held) := s.protectedExtent l r horizon
  let linked (kind : String) : Guard :=
    match l.items.find? (fun item => item.kind.pin == kind) with
    | some item => .all [l.base r horizon,item.assigned r horizon]
    | none => gap kind "Entsprechender Teil der Hauptschuld in der Akte"
  ⟨prefixId ++ id,story,[
    finding r "current-liability" principalSource
      (amount.elim "Der abgegrenzte Haftungsbetrag bleibt zu prüfen."
        (fun value => s!"Der Umfang der geprüften Bürgschaft beträgt {value} Cent.")) g,
    finding r "fault-or-default" defaultSource "Dieser belegte, durch Verschulden oder Verzug entstandene Teil gehört zur berücksichtigten Hauptschuld."
      (linked defaultSource),
    finding r "later-expansion-excluded" independentActSource "Das spätere Rechtsgeschäft des Hauptschuldners erweitert diese Bürgschaft nicht."
      (.all [r.active horizon,p.additionExcluded r horizon]),
    finding r "termination-and-recovery-costs" costsSource "Zugeordnete und vom Hauptschuldner zu ersetzende Kündigungs- oder Rechtsverfolgungskosten sind erfasst."
      (linked costsSource),
    finding r "defence" defencesSource "Der Bürge kann sich auf die konkret zugeordnete Einrede des Hauptschuldners berufen."
      (d.available r horizon),
    finding r "limited-heir-not-available" heirSource "Die Beschränkung der Erbenhaftung ist als solche keine Einrede des Bürgen."
      (d.excludedInheritanceBenefit r horizon),
    finding r "waiver-does-not-remove" waiverSource "Der Verzicht des Hauptschuldners lässt die bezeichnete Einrede des Bürgen bestehen."
      (d.survivesDebtorWaiver r horizon),
    finding r "joint-liability" cosuretiesSource
      (common.elim "Der gemeinsam gedeckte Umfang bleibt zu prüfen."
        (fun value => s!"Der gemeinsame Umfang der gesamtschuldnerischen Haftung beträgt {value} Cent.")) joint,
    finding r "avoidance-right-bars-demand" voidableSource "Das für den Hauptschuldner fortbestehende Anfechtungsrecht trägt die Befriedigungsverweigerung."
      (a.withholds r horizon),
    finding r "setoff-bars-demand" setoffSource "Die Aufrechnungsmöglichkeit des Gläubigers gegen die fällige Forderung des Hauptschuldners trägt eine Befriedigungsverweigerung."
      (s.available r horizon),
    finding r "setoff-extent" setoffSource
      (held.elim "Der auf die konkrete Bürgschaft begrenzte Betrag bleibt offen."
        (fun value => s!"Die vorläufige Befriedigungsverweigerung umfasst hier {value} Cent.")) right
  ],some horizon,[],[]⟩

def package : Package := ⟨"surety-agreement-and-limits","Bürgschaftserklärung, Haftungsumfang und Einreden nach §§ 765–770 BGB",[
  agreementCase "written" "Wirksame schriftliche Erteilung ist dem betroffenen Gläubiger zugeordnet.",
  agreementCase "future" "Die schriftliche Bürgschaft betrifft eine konkret bestimmbare künftige Drittschuld." future,
  agreementCase "conditional" "Mit der Bürgschaft wird eine rechtlich bedingte Drittschuld bezeichnet." conditional,
  agreementCase "electronic" "Die Erteilung wurde elektronisch übermittelt. Die Bürgschaft ist auf Seiten des Bürgen kein Handelsgeschäft." withoutWriting,
  agreementCase "commercial" "Die konkret zugeordnete Bürgschaft ist auf Seiten des Bürgen nachweislich ein Handelsgeschäft."
    {withoutWriting with commercial := merchant},
  agreementCase "other-commercial" "Die Handelsakte gehört zu einem anderen Bürgen und lässt die Anwendung der Formvorschrift offen."
    {withoutWriting with commercial := .commercial {key with surety := "Anderer Bürge"} .yes},
  agreementCase "authorized-payment" "Der Bürge erfüllt 50 Euro der Drittschuld durch Zahlung an eine nachweislich Empfangsberechtigte."
    withoutWriting {cure with receivedBy := "Ermächtigte Empfangsstelle",authorizedToReceiveForCreditor := .yes},
  agreementCase "debtors-payment" "50 Euro stammen vom Hauptschuldner. Der Bürge hat den bezeichneten Betrag nicht gezahlt."
    withoutWriting {cure with paidBy := debt.debtor},
  agreementCase "payment-order-open" "Vertragsannahme und Teilzahlung tragen dieselbe Marke. Eine gesonderte Reihenfolge fehlt."
    withoutWriting {cure with payment.atTime := promise.accepted.atTime},
  debtCase "current-and-increased" "Die derzeitige Restschuld beträgt 1.000 Euro. Verzug und zugeordnete Kosten kommen hinzu. Eine spätere Vertragsaufstockung von 500 Euro bleibt außerhalb dieser Bürgschaft.",
  debtCase "repayment-and-cap" "Der konkrete Deckungsrahmen beträgt 500 Euro. Weitere geschuldete Positionen ändern diesen in der Akte zugeordneten Rahmen nicht."
    (l := limited),
  debtCase "double-count-input" "Dieselbe belegte Forderungsposition ist doppelt in die Schuldübersicht aufgenommen worden."
    (l := {ledger with items := [base,base]}),
  debtCase "not-yet-existing" "Eine wirksame Bürgschaft erfasst eine bezeichnete künftige Forderung, die bis zur Bewertung noch nicht entstanden ist."
    future {ledger with currentlyExists := .no},
  debtCase "fault-not-default" "Die Zusatzposition wurde durch Verschulden des Hauptschuldners verursacht. Ein besonderer Verzug ist für diese Position nicht maßgeblich."
    (l := {ledger with items := [base,{delayed with kind := .causedByDebtorFault}]}),
  debtCase "waiver" "Nur der Hauptschuldner hat auf die konkret bestehende Einrede verzichtet."
    (d := {defences with debtorWaivedThisDefence := .yes}),
  debtCase "heir" "Der einzige Einwand stützt sich auf die gesetzlich begrenzte Haftung der Erbin."
    (d := heirOnly),
  debtCase "common-contract" "Beide Bürgen haben im selben Vertrag dieselbe Teilforderung gesichert, deren Deckung sich bis 300 Euro überschneidet."
    (pair := shared unified) (second := unified),
  debtCase "no-covered-overlap" "Die beiden Bürgen decken nach der Fallfeststellung verschiedene Teilpositionen."
    (pair := {shared other with sameUnderlyingCoveredPart := .no}),
  debtCase "different-avoidance" "Das Anfechtungsrecht betrifft einen anderen Vertrag."
    (a := {avoidance with toAvoid := "Anderes Rechtsgeschäft"}),
  debtCase "counter-not-due" "Die konkrete Forderung des Hauptschuldners gegen den Gläubiger ist noch nicht fällig."
    (s := {setoff with debtorCounterclaimCurrentlyDue := .no}),
  debtCase "offset-amount-open" "Die gerichtete Aufrechnungslage steht fest. Der geschützte Betrag ist noch nicht zuverlässig beziffert."
    (s := {setoff with reviewed.amounts := none}),
  debtCase "offset-amount-capped" "Die Gläubigeraufrechnung liegt für 600 Euro vor. Die konkrete Bürgschaft deckt davon nur 500 Euro."
    (l := limited)
]⟩

end GermanLegalLean.BGB.SuretyAgreementCases
