import GermanLegalLean.Statutes.BGB.SuretyRelease
import GermanLegalLean.Statutes.BGB.TimedSuretyship

namespace GermanLegalLean.BGB.SuretyReleaseCases

open SuretyAgreement SuretyScopeAndDefences SuretyEnforcement SuretyRelease TimedSuretyship
open PerformanceBreach (Occurrence)

private def event (id : String) (time : Tick) : Occurrence := ⟨id,time,.yes⟩
private def assessed : Tick := 100
private def debt : PrincipalKey := ⟨"Hauptschuld HA87","Forderungsgrund HA87","Rita","Maksim"⟩
private def key : SuretyKey := ⟨"Bürgschaft BR27","Irina",debt⟩
private def accepted : Undertaking :=
  ⟨key,debt.creditor,event "Annahme BR27" 19,.existing .yes,.yes,.yes,.yes⟩
private def signed : Declaration := ⟨key,key.surety,debt.creditor,event "Schriftliche Erteilung BR27" 8,
  some (.assessed ⟨"Schriftliche Erteilung BR27",debt.creditor,⟨8,9,.yes,.yes⟩,.yes⟩),
  .paper {actualDocument := .yes,handwrittenNameSignature := .yes},.yes⟩
private def surety : Review := ⟨accepted,signed,.nonCommercial .yes⟩
private def nominal (cutoff : Tick) (cents : Nat) : LiabilityLedger :=
  ⟨key,cutoff,.yes,[⟨debt,"Offener Teil HA87",event "Entstehung der Hauptschuld" 6,.principalBalance,.found cents,.yes,.yes⟩],
    .yes,.unlimitedInThisCalculation .yes⟩
private def mandate : UndertakingReason := .mandate key debt.debtor (event "Auftrag des Hauptschuldners" 7) .yes
private def mandateWithout : UndertakingReason :=
  .managementWithoutMandate key debt.debtor .yes .yes
private def adversity : AssetDeterioration := ⟨debt,event "Belegte Verschlechterung" 55,.yes,.yes,.unknown⟩
private def site : ChangeOfLocation :=
  .moved debt .residence "Beim alten Hof" "Außerhalb der bekannten Region" (event "Umzug des Hauptschuldners" 60) .yes .unknown
private def debtorDefault : PerformanceBreach.Facts := {
  PerformanceBreach.Examples.calendar with
  asOf := assessed
  obligation := debt.obligation
  creditor := debt.creditor
  debtor := debt.debtor
}
private def executable := ExecutableJudgment.mk key (event "Vollstreckbares Urteil" 59) debt.creditor key.surety .yes
private def substitute : AlternativeSecurity :=
  ⟨key,debt.debtor,key.surety,event "Ausreichende Sicherheit übertragen" 70,.found true,.yes⟩
private def collateral : SurrenderedRight := ⟨key,debt,"Hypothek XA2",.mortgage,debt.creditor,
  event "Sicherungsrecht entstanden" 50,event "Verzicht auf Hypothek XA2" 90,.yes,.yes,.found 25000,.unknown,.unknown,.unknown⟩

private def loanMandate : CreditOrder :=
  ⟨key,key.surety,debt.creditor,event "Auftrag zur Kreditgewährung" 10,.yes,.yes,.yes⟩
private def grant : CreditGrant :=
  ⟨debt,debt.creditor,loanMandate.directed.name,event "Erfüllter Kreditauftrag" 40,.loan,.yes,.unknown⟩

private def expiry : FixedTerm := ⟨key,event "Rechtlich bestimmtes Ende der Bürgschaft" 40,.yes,.unknown⟩
private def benefit (waiver : Waiver := .absent .yes) : BenefitFacts :=
  let cut := expiry.expiry.atTime
  let location : Locations := ⟨debt,cut,.found "Haus am Eichenweg" .yes,.absent .yes,.unknown⟩
  ⟨surety,nominal cut 82000,cut,.money .yes location,⟨[],.yes⟩,⟨[],.yes,.yes⟩,
    waiver,.absentOrNotSubstantial .yes,.noneOperative .yes,⟨debt,cut,.no⟩⟩
private def collection : CollectionPath :=
  ⟨debt,"Einziehung HA87",event "Beginn der Einziehung" 43,event "Beendigung der Einziehung" 76,
    .yes,.yes,.unknown⟩
private def claimNotice (basis : Occurrence) (issued received : Tick) : Notice :=
  let id := "Bezeichnete Inanspruchnahme aus " ++ basis.name
  ⟨key,debt.creditor,key.surety,event id issued,
    some (.assessed ⟨id,key.surety,⟨issued,received,.yes,.yes⟩,.yes⟩),.yes,.yes,basis.name,.unknown⟩
private def collected : ExpiryReview :=
  ⟨surety,expiry,⟨benefit (.absent .yes),.yes⟩,
    .collection collection (claimNotice collection.completion 80 81),assessed,.yes,.unknown⟩
private def direct : ExpiryReview :=
  ⟨surety,expiry,⟨benefit (.principalDebtorClause key (event "Selbstschuldnerklausel" 18) .yes),.yes⟩,
    .direct (claimNotice expiry.expiry 42 43),assessed,.yes,.unknown⟩
private def afterCollection := nominal collection.completion.atTime 65000
private def atExpiry := nominal expiry.expiry.atTime 82000
private def openIssue (g : Guard) : Bool := !(g.established || g.established false)

set_option maxRecDepth 20000
set_option maxHeartbeats 37000000

theorem the_four_separate_release_grounds_are_tied_to_this_authorized_suretyship :
    (mayDemandRelease mandate [.financial adversity] surety assessed .yes).established ∧
    (mayDemandRelease mandateWithout [.relocation site] surety assessed .yes).established ∧
    (mayDemandRelease mandate [.principalDelay debtorDefault] surety assessed .yes).established ∧
    (mayDemandRelease mandate [.judgment executable] surety assessed .yes).established ∧
    (mayDemandRelease .foreign [.judgment executable] surety assessed .yes).established false ∧
    (mayDemandRelease mandate [.financial adversity] surety assessed .no).established false := by decide

theorem appropriate_security_can_substitute_only_while_this_principal_debt_is_not_due :
    (mayProvideSecurity mandate [.financial adversity] surety assessed .yes (.found true)).established ∧
    (mayProvideSecurity mandate [.financial adversity] surety assessed .yes (.found false)).established false ∧
    (substitute.canSubstitute mandate [.financial adversity] surety assessed .yes).established ∧
    ({substitute with principalNotDueAtFulfilment := .found false}.canSubstitute mandate [.financial adversity]
      surety assessed .yes).established false ∧
    openIssue ({substitute with principalNotDueAtFulfilment := .unknown}.canSubstitute mandate [.financial adversity]
      surety assessed .yes) := by decide

theorem a_later_security_has_its_own_counterfactual_recovery_and_requires_actual_surrender :
    (collateral.releasedAmount (nominal assessed 70000) surety assessed).2 = some 25000 ∧
    (collateral.aroseAfterUndertaking (nominal assessed 70000) surety assessed).established ∧
    ({collateral with kind := .shipMortgage}.releasedAmount (nominal assessed 18000) surety assessed).2 = some 18000 ∧
    ({collateral with legallyAbandonedThisLiveSecurity := .no}.releasedAmount
      (nominal assessed 70000) surety assessed).2 = none ∧
    ({collateral with began := event "Altes Sicherungsrecht" 5, abandoned := event "Frühere Aufgabe" 17}.releasedAmount
      (nominal assessed 70000) surety assessed).2 = none ∧
    ({collateral with secured.obligation := "Andere besicherte Forderung"}.releasedAmount
      (nominal assessed 70000) surety assessed).2 = none := by decide

theorem prompt_collection_and_direct_notice_use_different_bases_and_different_amount_dates :
    (collected.maximumCollecting afterCollection).2 = some 65000 ∧
    (collected.maximumCollecting atExpiry).2 = none ∧
    (direct.maximumDirect atExpiry).2 = some 82000 ∧
    (direct.maximumDirect afterCollection).2 = none ∧
    ({collected with history := .absentAfterOrdinaryCollectionRequirement .yes}.collectionReleased).established ∧
    ({direct with history := .absentAfterPromptDirectNoticeRequirement .yes}.directReleased).established ∧
    openIssue ({direct with history := .unknown}.directReleased) ∧
    (direct.collectionReleased).established false := by decide

private def lateNotice : Notice :=
  {claimNotice expiry.expiry 78 80 with promptAfterRelatedEvent := .no}

theorem a_late_notice_requires_a_complete_alternative_record_for_release :
    openIssue ({direct with history := .direct lateNotice}.directReleased) ∧
    ({direct with
      history := .direct lateNotice
      noOtherApplicablePathAfterCompleteReview := .yes}.directReleased).established ∧
    ({direct with
      limit.expiry := event "Früherer Stichtag" 17
      history := .absentAfterPromptDirectNoticeRequirement .yes}.directReleased).established false := by decide

theorem a_real_credit_grant_in_own_name_and_for_own_account_entails_the_statutory_suretyship :
    (loanMandate.statutorySuretyship grant assessed).established ∧
    (loanMandate.statutorySuretyship {grant with kind := .financingAid} assessed).established ∧
    ({loanMandate with lenderActsOnOwnAccount := .no}.statutorySuretyship grant assessed).established false ∧
    openIssue ({loanMandate with lenderActsInOwnName := .unknown}.statutorySuretyship grant assessed) ∧
    (loanMandate.statutorySuretyship {grant with lender := "Anderer Kreditgeber"} assessed).established false := by decide

private def prefixId := "surety-release-"

private def output (id source phrase : String) (g : Guard) : Branch String :=
  ⟨prefixId ++ id,[source],key.contract ++ " · " ++ debt.obligation,phrase,g,none⟩

private def releaseClaim (id story : String) (grounds : List ReleaseTrigger := [.financial adversity])
    (reason : UndertakingReason := mandate) (safe : AlternativeSecurity := substitute)
    (notDue : Obligations.Datum Bool := .unknown) : PackageCase :=
  let groundsFindings := grounds.map fun trigger => output "condition" trigger.source
      "Der konkret ausgewiesene Befreiungsgrund ist für diese Bürgschaft belegt."
      (trigger.qualifies surety assessed)
  ⟨prefixId ++ id,story,groundsFindings ++ [
    output "demand" releaseRightSource "Die Bürgin kann vom Hauptschuldner Befreiung verlangen."
      (mayDemandRelease reason grounds surety assessed .yes),
    output "availability-of-security" substituteSource "Der Hauptschuldner kann zum Prüfzeitpunkt Sicherheit anstelle der Befreiung leisten."
      (mayProvideSecurity reason grounds surety assessed .yes notDue),
    output "alternative-security" substituteSource "Die tatsächlich bereitgestellte Sicherheit kann die Befreiung in diesem Fall ersetzen."
      (safe.canSubstitute reason grounds surety assessed .yes)
  ],some assessed,[],[]⟩

private def securityLoss (id story : String) (s : SurrenderedRight := collateral) (l : LiabilityLedger := nominal assessed 70000) : PackageCase :=
  let (qualifies,extent) := s.releasedAmount l surety assessed
  ⟨prefixId ++ id,story,[
    output "loss" surrenderedSource
      (extent.elim "Die Auswirkung der aufgegebenen Sicherheit bleibt zu prüfen."
        (fun value => s!"Die Bürgin wird im konkret gedeckten Teil von {value} Cent frei.")) qualifies,
    output "later-security" laterSecuritySource "Auch das erst nach Übernahme der Bürgschaft entstandene Sicherungsrecht ist einbezogen."
      (s.aroseAfterUndertaking l surety assessed)
  ],some assessed,[],[]⟩

private def termCase (id story : String) (e : ExpiryReview) : PackageCase :=
  let (c,collecting) := e.maximumCollecting afterCollection
  let (d,directly) := e.maximumDirect atExpiry
  ⟨prefixId ++ id,story,[
    output "expiry-with-collection" collectionSource "Die Bürgin wird mangels rechtzeitiger Einziehung oder Anzeige nach Ablauf der Befristung frei."
      e.collectionReleased,
    output "expiry-without-collection" directSource "Wenn die Einrede nicht zusteht, wird die Bürgin mangels rechtzeitiger Anzeige nach Ablauf der Zeit frei."
      e.directReleased,
    output "amount-at-end" collectionAmountSource
      (collecting.elim "Haftungsumfang zum maßgeblichen Verfahrensende bleibt zu prüfen."
        (fun n => s!"Die Haftungsgrenze am Ende des Verfahrens beträgt {n} Cent.")) c,
    output "amount-at-expiry" directAmountSource
      (directly.elim "Haftungsumfang zum Ablauf der bestimmten Zeit bleibt zu prüfen."
        (fun n => s!"Die Haftungsgrenze bei Fristablauf beträgt {n} Cent.")) d
  ],some assessed,[],[]⟩

private def creditCase (id story : String) (m : CreditOrder := loanMandate) (g : CreditGrant := grant) : PackageCase :=
  ⟨prefixId ++ id,story,[
    output "credit-order" creditOrderSource "Der Auftraggeber haftet aufgrund des erfüllten konkreten Kreditauftrags als Bürge."
      (m.statutorySuretyship g assessed)
  ],some assessed,[],[]⟩

def package : Package := ⟨"surety-release-and-term","Befreiung, Sicherheit, Bürgschaft auf Zeit und Kreditauftrag nach §§ 775–778 BGB",[
  releaseClaim "financial-deterioration" "Der Hauptschuldner hat den konkreten Auftrag erteilt. Seine Vermögenslage hat sich wesentlich verschlechtert und die Hauptschuld ist noch nicht fällig."
    (notDue := .found true),
  releaseClaim "location" "Rechte aus belegter Geschäftsführung ohne Auftrag und nachträglicher, wesentlich erschwerender Ortswechsel liegen vor."
    [.relocation site] mandateWithout,
  releaseClaim "debtor-delay" "Der Hauptschuldner ist mit genau der gesicherten Leistung nach dem geprüften Kalenderfall im Verzug." [.principalDelay debtorDefault],
  releaseClaim "judgment" "Aus der bezeichneten Forderung ist ein vollstreckbares Urteil gegen die Bürgin erwirkt worden." [.judgment executable],
  releaseClaim "nonmatching-mandate" "Das Urteil ist belegt. Der Bürgschaftsauftrag stammt aus einer fremden Angelegenheit."
    [.judgment executable] .foreign,
  releaseClaim "security-after-maturity" "Die erfasste Sicherheit wird erst nach Eintritt der Fälligkeit übertragen."
    (safe := {substitute with principalNotDueAtFulfilment := .found false}) (notDue := .found false),
  securityLoss "later-mortgage" "Das später entstandene Sicherungsrecht ist aufgegeben worden. Durch seine Erhaltung wären 250 Euro Ersatz möglich gewesen.",
  securityLoss "loss-capped" "Der verbliebene Umfang der Bürgschaft beträgt 180 Euro. Der davon erfasste Ausfall ist auf diesen Betrag begrenzt."
    {collateral with kind := .shipMortgage} (nominal assessed 18000),
  securityLoss "not-relinquished" "Die bezeichnete Sicherheit wurde trotz der behaupteten Aufgabe rechtlich aufrechterhalten."
    {collateral with legallyAbandonedThisLiveSecurity := .no},
  securityLoss "prior-security-loss" "Die Sicherheit wurde bereits vor der Übernahme der Bürgschaft aufgegeben."
    {collateral with began := event "Altes Sicherungsrecht" 5, abandoned := event "Frühere Aufgabe" 17},
  termCase "proved-collection" "Einrede der Vorausklage steht zu. Rechtzeitige Einziehung, Fortsetzung und Anzeige zum Verfahrensende sind belegt." collected,
  termCase "missing-collection" "Einrede der Vorausklage steht zu. Nach Ablauf der maßgeblichen Zeit ist das Fehlen des erforderlichen Verlaufs vollständig festgestellt."
    {collected with history := .absentAfterOrdinaryCollectionRequirement .yes},
  termCase "direct-notice" "Wirksame Selbstschuldnerklausel. Rechtzeitiger Zugang der Anzeige über die konkrete Inanspruchnahme ist belegt." direct,
  termCase "missing-direct-notice" "Die Einrede steht nicht zu. Rechtzeitig erfolgte Anzeige fehlt nach vollständiger Akte."
    {direct with history := .absentAfterPromptDirectNoticeRequirement .yes},
  termCase "notice-open" "Der Ablauf liegt vor. Die Zustellakte ist noch offen." {direct with history := .unknown},
  termCase "late-notice-incomplete-file" "Eine verspätete Anzeige liegt vor. Frühere Anzeigen sind noch nicht abschließend geprüft."
    {direct with history := .direct lateNotice},
  termCase "late-notice-complete-file" "Die belegte Anzeige war verspätet. Nach vollständiger Prüfung gab es keine andere rechtzeitige Anzeige."
    {direct with history := .direct lateNotice,noOtherApplicablePathAfterCompleteReview := .yes},
  termCase "expiry-before-undertaking" "Der angebliche Fristablauf lag bereits vor der Übernahme der Bürgschaft."
    {direct with limit.expiry := event "Früherer Stichtag" 17, history := .absentAfterPromptDirectNoticeRequirement .yes},
  creditCase "loan-order" "Der Beauftragte gewährt die zur genau bezeichneten Schuld führende Finanzierung in eigenem Namen und auf eigene Rechnung.",
  creditCase "not-own-account" "Der Beauftragte gewährt die Finanzierung nicht auf eigene Rechnung."
    {loanMandate with lenderActsOnOwnAccount := .no},
  creditCase "aid-and-not-loan" "Die auftragsgemäß gewährte Finanzierung ist rechtlich als Finanzierungshilfe eingeordnet."
    loanMandate {grant with kind := .financingAid}
]⟩

end GermanLegalLean.BGB.SuretyReleaseCases
