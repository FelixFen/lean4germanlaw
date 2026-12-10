import GermanLegalLean.Statutes.BGB.DirectionPerformance

namespace GermanLegalLean.BGB.DocumentaryDirectionCases

open DocumentaryDirections DirectionPerformance
open PerformanceBreach (Occurrence Record)

private def key : Key := ⟨"Urkunde U402","Salma","Noah","Mira"⟩
private def event (name : String) (time : Tick) : Occurrence := ⟨name,time,.yes⟩
private def assessed : Tick := 90
private def delivered := event "Original U402 an Mira" 26
private def directive : Direction :=
  ⟨key,.money "EUR",event "U402 fertig" 9,
    ⟨key.document,key.issuer,key.beneficiary,delivered,.yes⟩,.yes,.yes,.unknown,.yes⟩
private def paper : Form.DeclarationFacts := {actualDocument := .yes,handwrittenNameSignature := .yes}
private def early : Acceptance :=
  ⟨key,key.drawee,key.beneficiary,event "Vermerk A104" 16,paper,.yes,.yes,.beforeHanding .unknown⟩
private def late : Acceptance :=
  ⟨key,key.drawee,key.beneficiary,event "Vermerk A109" 34,paper,.yes,.yes,
    .afterHanding (.assessed ⟨"Vermerk A109",key.beneficiary,⟨34,37,.yes,.yes⟩,.yes⟩) .unknown⟩
private def inconsistentLate : Acceptance := {late with
  route := .afterHanding (.assessed ⟨"Vermerk A109",key.beneficiary,⟨31,37,.yes,.yes⟩,.yes⟩) .unknown}
private def tender : SurrenderFile :=
  .tender key.document key.beneficiary key.drawee (event "Angebot der Rückgabe" 41) .yes .unknown .yes
private def oldTender : SurrenderFile :=
  .tender key.document key.beneficiary key.drawee (event "Früheres Angebot" 30) .yes .unknown .unknown
private def transaction : ActualPerformance :=
  ⟨key,key.drawee,key.beneficiary,event "Tatsächliche Zahlung Mira" 60,
    .money "EUR",.found 28000,.yes,.unknown⟩
private def loan : DraweeDebt :=
  ⟨key,⟨"F-7824","Noahs Schuld gegenüber Salma",key.issuer,key.drawee⟩,.money "EUR",.yes,.yes⟩
private def credit : ExtinguishmentLedger :=
  ⟨loan.obligation,transaction.performed.name,transaction.performed.atTime,.money "EUR",.found 16000,.yes⟩
private def aim : IssuersPurpose := ⟨key,key.issuer,key.beneficiary,"Salmas Leistung für Mira P6",.yes⟩
private def paid : Record ActualPerformance := ⟨some transaction,.yes⟩
private def openIssue (g : Guard) : Bool := !(g.established || g.established false)

set_option maxRecDepth 22000
set_option maxHeartbeats 30000000

theorem the_handing_of_a_qualifying_document_authorizes_both_roles_without_a_prior_acceptance :
    (directive.recipientAuthority assessed).established ∧
    (directive.draweeAuthority assessed).established ∧
    ({directive with property := .fungibles "Normpakete Kopierpapier Sorte D" .yes}.recipientAuthority assessed).established ∧
    ({directive with property := .other .yes}.draweeAuthority assessed).established false ∧
    openIssue ({directive with delivered.receivedBy := "Andere Adressatin"}.recipientAuthority assessed) := by decide

theorem acceptance_by_prior_notation_only_binds_upon_handing_and_a_later_notation_requires_access :
    (early.writtenNotation directive 20).established ∧
    (early.dutyToRecipient directive 20).established false ∧
    (early.effective directive 26).2 = some 26 ∧
    (late.effective directive 36).2 = none ∧
    (late.effective directive 37).2 = some 37 ∧
    (inconsistentLate.effective directive assessed).2 = none := by decide

theorem permissible_objections_depend_on_the_source_of_the_defence_and_the_specific_recipient :
    (DefenceReason.textOfInstruction key.document .yes |>.allowed early directive assessed).established ∧
    (DefenceReason.directAgainstRecipient key.drawee key.beneficiary "Eigene Forderung gegen Mira" .yes
      |>.allowed early directive assessed).established ∧
    (DefenceReason.textOfAcceptance early.placed.name .yes |>.allowed early directive assessed).established ∧
    (DefenceReason.otherRelationship .yes |>.allowed early directive assessed).established false ∧
    (DefenceReason.validityOfAcceptance early.placed.name .yes
      |>.allowed {early with signature.actualDocument := .no} directive assessed).established ∧
    (DefenceReason.validityOfAcceptance early.placed.name .yes |>.allowed early directive 13).established false ∧
    ({early with signature.actualDocument := .no}.dutyToRecipient directive assessed).established false := by decide

theorem a_duty_from_acceptance_is_separate_from_demanding_performance_against_the_original :
    (early.dutyToRecipient directive assessed).established ∧
    (tender.forPerformance directive early assessed).established ∧
    (SurrenderFile.incomplete .yes |>.forPerformance directive early assessed).established false ∧
    openIssue (SurrenderFile.unknown |>.forPerformance directive early assessed) ∧
    openIssue (oldTender.forPerformance directive late assessed) ∧
    (SurrenderFile.tender key.document key.beneficiary key.drawee (event "Angebot vor Besitz" 15) .yes .unknown .yes
      |>.forPerformance directive early assessed).established false := by decide

theorem actual_performance_partially_extinguishes_the_correct_debt_and_the_debt_alone_does_not_impose_a_duty :
    (credit.credited loan transaction directive assessed).2 = some 16000 ∧
    (credit.credited loan {transaction with quantity := .found 9000} directive assessed).2 = some 9000 ∧
    (credit.credited loan transaction directive 45).2 = none ∧
    (credit.credited loan {transaction with measure := .money "USD"} directive assessed).2 = none ∧
    (loan.noDutyFromDebtAlone directive assessed).established := by decide

theorem issuer_performance_follows_actual_performance_even_without_an_acceptance :
    (early.dutyToRecipient directive 45).established ∧
    (aim.effect directive paid 45).1.established false ∧
    (aim.effect directive paid assessed).2 = some 60 ∧
    (aim.effect directive (⟨none,.yes⟩ : Record ActualPerformance) assessed).1.established false ∧
    openIssue (aim.effect directive (⟨none,.unknown⟩ : Record ActualPerformance) assessed).1 ∧
    (aim.effect directive {paid with selected := some {transaction with quantity := .unknown}} assessed).2 = some 60 ∧
    (credit.credited loan {transaction with quantity := .unknown} directive assessed).2 = none ∧
    (aim.effect directive {paid with selected := some {transaction with paidTo := "Nicht Mira"}} assessed).2 = none := by decide

private def item (label source target finding : String) (proof : Guard) (time : Option Tick := none) : Branch String :=
  ⟨"documentary-direction-" ++ label,[source],target,finding,proof,time⟩

private def authorityCase (id story : String) (d : Direction := directive) (cutoff : Tick := assessed) : PackageCase :=
  ⟨"documentary-direction-" ++ id,story,[
    item "recipient" receiveSource d.key.beneficiary "Der bezeichnete Empfänger darf die Leistung im eigenen Namen erheben."
      (d.recipientAuthority cutoff),
    item "drawee" performSource d.key.drawee "Der Angewiesene darf auf Rechnung des Anweisenden an den Empfänger leisten."
      (d.draweeAuthority cutoff)
  ],some cutoff,[],[]⟩

private def approvalCase (id story : String) (a : Acceptance) (cutoff : Tick := assessed)
    (surrender : SurrenderFile := tender) : PackageCase :=
  let (g,time) := a.effective directive cutoff
  let previous := a.precedesHanding directive cutoff
  ⟨"documentary-direction-" ++ id,story,[
    item "notation" notationSource key.document "Der konkrete Annahmevermerk ist schriftlich auf der Anweisung angebracht."
      (a.writtenNotation directive cutoff),
    item "prior-notation" earlySource key.document "Der frühere schriftliche Vermerk wird mit der Aushändigung gegenüber dem Empfänger wirksam."
      previous (if previous.established then time else none),
    item "acceptance" dutySource key.drawee "Nach einer wirksamen Annahme besteht die bezeichnete Pflicht gegenüber dem Anweisungsempfänger." g time,
    item "against-surrender" handbackSource key.document "Die Leistung ist gegen ordnungsgemäße Aushändigung der Originalurkunde geschuldet."
      (surrender.forPerformance directive a cutoff)
  ],some cutoff,[],[]⟩

private def defenceCase (id story : String) (r : DefenceReason) (a : Acceptance := early) : PackageCase :=
  let finding := item "asserted-defence" defenceSource key.document
      "Die bezeichnete Einwendung liegt in einer gegenüber diesem Empfänger zulässigen Kategorie."
      (r.allowed a directive assessed)
  ⟨"documentary-direction-" ++ id,story,[
    {finding with sources := if r.source == defenceSource then finding.sources else r.source :: finding.sources}
  ],some assessed,[],[]⟩

private def performanceCase (id story : String) (p : Record ActualPerformance := paid) (cutoff : Tick := assessed) : PackageCase :=
  let (legal,when) := aim.effect directive p cutoff
  let (comp,amount) := match p.selected with
    | some candidate => credit.credited loan candidate directive cutoff
    | none => (p.guard "Belegte Erfüllung auf die Schuld im Deckungsverhältnis" [creditToDraweeSource] (fun _ => .bottom),none)
  let quantified := amount.elim "Befreiung von der konkret bezeichneten Deckungsschuld im Umfang der bewirkten Leistung."
    (fun n => s!"Die bezeichnete Deckungsschuld erlischt in Höhe von {n} Cent.")
  ⟨"documentary-direction-" ++ id,story,[
    item "drawee-credit" creditToDraweeSource loan.obligation.obligation quantified comp,
    item "debt-alone" noAutomaticDutySource loan.obligation.obligation
      "Die Schuld gegenüber der Anweisenden begründet für sich keine Annahme- oder Leistungspflicht aus der Anweisung."
      (loan.noDutyFromDebtAlone directive cutoff),
    item "issuer-effect" creditToIssuerSource aim.underlyingPerformance "Die Leistung der Anweisenden wird durch tatsächliche Leistung des Angewiesenen bewirkt." legal when
  ],some cutoff,[],[]⟩

def package : Package := ⟨"documentary-directions","Anweisung, Annahme und Erfüllung nach §§ 783–788 BGB",[
  authorityCase "money-delivered" "Das Original einer eindeutigen Anweisung über eine Geldleistung ist dem bezeichneten Empfänger ausgehändigt.",
  authorityCase "wrong-beneficiary" "Der Beleg betrifft die Aushändigung einer Urkunde an eine andere Person."
    {directive with delivered.receivedBy := "Andere Adressatin"},
  authorityCase "fungible-performance" "Die Urkunde weist die Lieferung vertretbarer Sachen bestimmter Gattung an."
    {directive with property := .fungibles "Normpakete Kopierpapier Sorte D" .yes},
  authorityCase "unique-object" "Die Anweisung bezeichnet einen einzigen individuellen Gegenstand als Leistung."
    {directive with property := .other .yes},
  approvalCase "written-before-handing" "Der Angewiesene hat bei t=16 vermerkt. Das Original wurde erst bei t=26 ausgehändigt." early 55,
  approvalCase "handing-still-in-future" "Der schriftliche Vermerk liegt vor. Bei t=20 ist das Original noch nicht ausgehändigt." early 20,
  approvalCase "accepted-after-handing" "Der spätere schriftliche Vermerk bei t=34 geht bei t=37 dem Empfänger nachweislich zu." late 55,
  approvalCase "surrender-missing" "Die Annahme ist wirksam. Angebot oder Aushändigung des Originals fehlt nach der vollständig geprüften Akte."
    early assessed (.incomplete .yes),
  approvalCase "earlier-tender-without-continuation" "Vor Annahme gab es ein Rückgabeangebot. Ob es für die aktuelle Leistung fortbesteht, ist offen."
    late assessed oldTender,
  approvalCase "actual-surrender" "Nach Annahme wird das Original für die konkrete Leistung an den Angewiesenen ausgehändigt."
    early assessed (.actual key.document key.beneficiary key.drawee (event "Original zurück" 50) .yes .unknown .yes),
  defenceCase "direct-defence" "Der Angewiesene hat eine belegte Einwendung unmittelbar gegenüber dem Anweisungsempfänger."
    (.directAgainstRecipient key.drawee key.beneficiary "Eigene Forderung gegen Mira" .yes),
  defenceCase "indirect-defence" "Der Einwendungsgrund betrifft ausschließlich das konkrete Verhältnis zur Anweisenden und ergibt sich aus keinem Urkundentext."
    (.otherRelationship .yes),
  defenceCase "acceptance-invalid" "Das Fehlen der Urkundenform betrifft den behaupteten Annahmevermerk selbst."
    (.validityOfAcceptance early.placed.name .yes) {early with signature.actualDocument := .no},
  defenceCase "instruction-text" "Die Einwendung ergibt sich aus dem Inhalt genau dieser Anweisung."
    (.textOfInstruction key.document .yes),
  defenceCase "acceptance-text" "Eine Umfangsgrenze in der wirksam gewordenen Annahme ist im konkreten Fall belegt."
    (.textOfAcceptance early.placed.name .yes),
  performanceCase "actual-payment" "Annahme ist für diese tatsächliche Leistung nicht vorausgesetzt. Der Angewiesene zahlt 280 Euro, die offene Deckungsschuld beträgt 160 Euro.",
  performanceCase "partial-payment" "Der Angewiesene zahlt von der angewiesenen Leistung 90 Euro. Die offene Deckungsschuld liegt darüber."
    {paid with selected := some {transaction with quantity := .found 9000}},
  performanceCase "accepted-amount-unknown" "Die zugeordnete Leistung ist bei t=60 bewirkt. Ihr exakter Betrag ist unbekannt."
    {paid with selected := some {transaction with quantity := .unknown}},
  performanceCase "accepted-but-unpaid" "Die Annahme liegt vor. Die Zahlung wird erst bei t=60 erbracht und wird zum früheren Stichtag t=45 nicht als Erfüllung erfasst."
    paid 45,
  performanceCase "off-ledger-payee" "An eine andere Person gezahltes Geld lässt die Zuordnung der bezeichneten Leistung offen."
    {paid with selected := some {transaction with paidTo := "Nicht Mira"}},
  performanceCase "payment-file-open" "Die Frage der tatsächlichen Leistung bleibt offen, da kein vollständiger Zahlungsbeleg vorliegt." ⟨none,.unknown⟩
]⟩

end GermanLegalLean.BGB.DocumentaryDirectionCases
