import GermanLegalLean.Statutes.BGB.ReciprocalInheritanceContracts
import GermanLegalLean.Statutes.BGB.InheritanceContractCancellation

namespace GermanLegalLean.BGB.UnilateralInheritanceContractDispositions

open InheritanceContractDispositions (ReviewedContract)
open InheritanceContractCancellation (RescissionAgreement)
open TestamentaryDesignations (Will)
open TestamentRevocationSequence (SubsequentRevocation)
open ReciprocalInheritanceContracts (EffectiveWithdrawal Pair CommonIntent)
open InheritanceContractWithdrawal (RightCase PersonalNotice Ground)

abbrev unilateralSource := "bgb.2299.1.1.each-contracting-party-may-make-a-unilateral-testamentary-disposition"
abbrev correspondingSource := "bgb.2299.2.1.same-law-applies-as-for-a-testamentary-disposition"
abbrev agreementSource := "bgb.2299.2.2.additional-cancellation-by-contract-cancelling-a-contractual-disposition"
abbrev lapseSource := "bgb.2299.3.1.cancellation-of-the-inheritance-contract-ends-the-unilateral-disposition-absent-other-intent"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def emit (id subject outcome source : String) (guard : Guard) (t : Option Tick := none) : Branch String :=
  ⟨id,[source],subject,outcome,guard,if guard.established then t else none⟩

structure UnilateralClause where
  agreement : ReviewedContract
  clause : InheritanceContractDispositions.Disposition
  independentlyKnownAsPermittedByWill : Evidence := .unknown
  personallyMadeAndTestamentarilyCapable : Evidence := .unknown
  deriving Repr

def UnilateralClause.subject (u : UnilateralClause) : String := u.agreement.document.id ++ " · " ++ u.clause.clause ++ " · " ++ u.clause.declarant

def UnilateralClause.permitted (u : UnilateralClause) : Guard := .all [
  u.clause.appearsIn u.agreement unilateralSource,
  (match u.clause.mode with
   | .unilateral => .top
   | .contractual _ => .bottom
   | .unknown => gap unilateralSource "Einseitige oder vertragsmäßige Anordnung ist für den konkreten Text eingeordnet"
   | .disputed => fact unilateralSource "Einseitigkeit der Verfügung ist streitig" .disputed),
  fact unilateralSource "Der konkret bezeichnete Inhalt ist eine durch Testament zulässige Verfügungsart"
    u.independentlyKnownAsPermittedByWill,
  fact unilateralSource "Die bezeichnete Vertragspartei hat die einseitige Erklärung persönlich mit der erforderlichen Testierfähigkeit abgegeben"
    u.personallyMadeAndTestamentarilyCapable]

def UnilateralClause.asTestamentaryInstrument (u : UnilateralClause) : Will :=
  let c := u.agreement.document
  ⟨⟨c.caseId,"Einseitige Verfügung im Erbvertrag",c.asOf,c.appliesInThisEdition⟩,c.id,u.clause.declarant,
    InheritanceAcceptance.Observed.at c.concluded.atTime⟩

def UnilateralClause.revokedAsInATestament (u : UnilateralClause) (r : SubsequentRevocation) : Guard := .all [
  u.permitted,match r with
  | .testamentary _ | .physical _ => r.revokesClause u.asTestamentaryInstrument u.clause.clause correspondingSource
  | .returned .. => gap correspondingSource "Bei Rückgabe der Erbvertragsurkunde ist der besondere gemeinsame Vorgang nach § 2300 zu prüfen"
  | .externallyAssessed _ => gap correspondingSource "Die extern geprüfte Aufhebung ist einem konkreten gesetzlichen Aufhebungsweg zugeordnet"]

def UnilateralClause.findings (u : UnilateralClause) (revocation : Option SubsequentRevocation := none) : List (Branch String) :=
  [emit "2299-the-contracting-party-can-make-this-unilateral-testamentary-disposition" u.subject
    "Die konkrete Vertragspartei hat eine zulässige einseitige Verfügung von Todes wegen im Erbvertrag getroffen."
    unilateralSource u.permitted (some u.agreement.document.concluded.atTime),
   emit "2299-the-specific-ordinary-testamentary-revocation-applies-correspondingly" u.subject
    "Die genau bezeichnete spätere Erklärung widerruft die frühere einseitige Verfügung nach den für Testamente geltenden Regeln."
    correspondingSource (revocation.elim (.all [u.permitted,gap correspondingSource "Die konkrete testamentarische Bezugsregel und ihr Sachverhalt sind geprüft"])
      (u.revokedAsInATestament ·)) (revocation.map (·.time))]

private def sameOriginalContract (a b : ReviewedContract) : Bool :=
  a.document.id == b.document.id && a.document.caseId == b.document.caseId && a.document.asOf == b.document.asOf &&
  a.document.concluded.atTime == b.document.concluded.atTime && a.document.first.person == b.document.first.person &&
  a.document.second.person == b.document.second.person

structure AdditionalRescission where
  agreement : RescissionAgreement
  unilateralClause : String
  scopeOfThisCancellationEstablished : Evidence := .unknown
  deriving Repr

def AdditionalRescission.cancels (c : AdditionalRescission) (u : UnilateralClause) : Guard :=
  let acting := c.agreement.newCorrespondingParty (u.agreement.party u.clause.author)
  .all [u.permitted,c.agreement.satisfies,
    .check "Aufhebungsvertrag bezieht sich auf genau dieselbe ursprüngliche Vertragsurkunde und diese benannte einseitige Verfügung"
      (sameOriginalContract c.agreement.original u.agreement && c.unilateralClause == u.clause.clause),
    (match c.agreement.target with
     | .oneDisposition d _ => .check "Der Aufhebungsvertrag hebt auch eine konkret andere vertragsmäßige Verfügung auf" (d.clause != u.clause.clause)
     | .wholeContract _ => gap agreementSource "Die zeitgleich aufgehobene einzelne vertragsmäßige Verfügung ist konkret zugeordnet"
     | .unknown => gap agreementSource "Die durch den Aufhebungsvertrag aufgehobene vertragsmäßige Verfügung ist bestimmt"
     | .disputed => fact agreementSource "Auch die vertraglich aufgehobene vertragsmäßige Verfügung ist streitig" .disputed),
    acting.contribution.forSide u.clause.declarant agreementSource false,
    fact agreementSource "Der konkrete Aufhebungsvertrag erklärt zugleich die Aufhebung genau dieser einseitigen Verfügung"
      c.scopeOfThisCancellationEstablished]

def AdditionalRescission.finding (c : AdditionalRescission) (u : UnilateralClause) : Branch String :=
  emit "2299-the-agreement-cancels-both-the-contractual-and-this-unilateral-disposition" u.subject
    "Der konkrete Vertrag hebt zusammen mit einer vertragsmäßigen Verfügung auch die genau bezeichnete einseitige Verfügung auf."
    agreementSource (c.cancels u) (some c.agreement.newAgreement.contract.concluded.atTime)

inductive EntireCancellation where
  | byAgreement (verified : RescissionAgreement)
  | byReciprocalWithdrawal (verified : EffectiveWithdrawal) (pair : Pair) (intent : Option CommonIntent)
  | byEntireWithdrawal (r : RightCase) (declaration : PersonalNotice) (g : Ground)
  | unknown | disputed
  deriving Repr

def EntireCancellation.effective (c : EntireCancellation) (u : UnilateralClause) : Guard :=
  match c with
  | .byAgreement agreement => .all [agreement.satisfies,
      .check "Der wirksame Aufhebungsvertrag betrifft dieselbe ursprüngliche Urkunde" (sameOriginalContract agreement.original u.agreement),
      (match agreement.target with
       | .wholeContract _ => .top
       | .oneDisposition .. => .bottom
       | .unknown => gap lapseSource "Umfang der Vertragaufhebung ist auch für den ganzen Vertrag festgestellt"
       | .disputed => fact lapseSource "Reichweite der Aufhebung des ganzen Vertrags ist streitig" .disputed)]
  | .byReciprocalWithdrawal withdrawal pair intent => .all [
      .check "Der durch den Rücktritt aufgehobene beiderseitige Vertrag ist die ursprüngliche Urkunde"
        (sameOriginalContract pair.contract u.agreement),
      withdrawal.cancelsWhole pair intent]
  | .byEntireWithdrawal r n g => .all [
      .check "Das gesetzlich ausgeübte Rücktrittsrecht ist dem ursprünglichen Erbvertrag zugeordnet"
        (sameOriginalContract r.agreement u.agreement),
      (match r.target with | .entireContract => .top | .singleDisposition _ => .bottom),n.effective r g]
  | .unknown => gap lapseSource "Wirksamkeit und Umfang der Aufhebung des Erbvertrags sind festgestellt"
  | .disputed => fact lapseSource "Der behauptete gesamte Wegfall des Erbvertrags ist streitig" .disputed

def EntireCancellation.when : EntireCancellation → Option Tick
  | .byAgreement agreement => some agreement.newAgreement.contract.concluded.atTime
  | .byReciprocalWithdrawal withdrawal .. => some withdrawal.caseInfo.appliesAt
  | .byEntireWithdrawal r .. => some r.appliesAt
  | _ => none

structure RetainedIntent where
  contract : String
  clause : String
  person : String
  assessedAtThisCancellation : Tick
  anotherIntentForTheConcreteDisposition : Evidence := .unknown
  deriving Repr

def RetainedIntent.applies (i : RetainedIntent) (u : UnilateralClause) (r : EntireCancellation) : Guard :=
  if i.contract != u.agreement.document.id || i.clause != u.clause.clause ||
      i.person != u.clause.declarant || some i.assessedAtThisCancellation != r.when then
    gap lapseSource "Fortgeltungswille ist der konkret einseitigen Verfügung und dem tatsächlichen Aufhebungsvorgang zugeordnet"
  else fact lapseSource "Der Erblasser wollte die genau bezeichnete einseitige Verfügung bei dieser Vertragsaufhebung fortgelten lassen"
    i.anotherIntentForTheConcreteDisposition

def UnilateralClause.lapses (u : UnilateralClause) (r : EntireCancellation) (i : Option RetainedIntent) : Guard := .all [
  u.permitted,r.effective u,
  .deny (i.elim (gap lapseSource "Abweichender Wille des Erblassers bei dieser konkreten Aufhebung ist erforscht")
    (·.applies u r))]

def UnilateralClause.lapseFindings (u : UnilateralClause) (r : EntireCancellation) (i : Option RetainedIntent) : List (Branch String) :=
  [emit "2299-the-unilateral-clause-lapses-with-the-effectively-cancelled-inheritance-contract" u.subject
    "Mit der Aufhebung des ganzen Erbvertrags tritt die konkret bezeichnete einseitige Verfügung außer Kraft."
    lapseSource (u.lapses r i) r.when,
   emit "2299-the-specific-unilateral-clause-persists-because-of-the-testators-retention-intent" u.subject
    "Die einseitige Verfügung gilt wegen des konkret festgestellten Fortgeltungswillens trotz der Aufhebung des ganzen Erbvertrags fort."
    lapseSource (.all [u.permitted,r.effective u,
      i.elim (gap lapseSource "Der Fortgeltungswille ist der konkreten einseitigen Verfügung zugeordnet") (·.applies u r)]) r.when]

namespace Examples

open InheritanceContractChallenge.Examples (syntheticAttempt)
open InheritanceContractFormation (NotarialAppearance NotarialRecord)
open InheritanceAcceptance (Observed)

private def original := (syntheticAttempt 190 230 231 980).matter
private def sourced := original.agreement.document
private def clause : InheritanceContractDispositions.Disposition := {
  original.disposition with
  clause := "Einseitige Testamentsvollstreckerbestellung"
  kind := .other
  mode := .unilateral }
private def unilateral : UnilateralClause := ⟨original.agreement,clause,.yes,.yes⟩
private def laterWill : Will := {unilateral.asTestamentaryInstrument with id := "Späteres eigenständiges Testament J55",executed := Observed.at 340}
private def cancellation : SubsequentRevocation := .testamentary
  ⟨⟨unilateral.asTestamentaryInstrument,.individualDisposition clause.clause .yes,original.testator,laterWill.id,340,.yes⟩,
   .separatelyVerified laterWill .yes,"Widerruf der einseitigen Bestellung",.yes,.yes⟩
private def stamp : Tick := 440
private def side (first : Bool) :=
  let party := if first then sourced.first else sourced.second
  {party with actorCapacity.atConclusion := stamp}
private def newContract : InheritanceContractFormation.Contract := {
  sourced with
  id := "Notarielle Aufhebungsurkunde C90"
  first := side true
  second := side false
  concluded := ⟨"Übereinkunft C91",stamp,.yes⟩ }
private def appearance (first : Bool) : NotarialAppearance :=
  let party := side first
  ⟨party.person,party.person,"Verhandlung C98",⟨if first then "Persönliche Erklärung P9" else "Persönliche Erklärung P10",stamp,.yes⟩,
    .no,.no,.direct .yes⟩
private def record : NotarialRecord := ⟨newContract.id,"Verhandlung C98","Notarin Doris Beck","Verbundurkunde C92",
  appearance true,appearance false,.yes⟩
private def fullRescission : RescissionAgreement := ⟨original.agreement,⟨newContract,some record,none,.yes⟩,
  .wholeContract .yes,.lives sourced.first.person stamp .yes,.lives sourced.second.person stamp .yes,.yes⟩
private def selectiveRescission : RescissionAgreement := {fullRescission with target := .oneDisposition original.disposition .yes}
private def additional : AdditionalRescission := ⟨selectiveRescission,clause.clause,.yes⟩
private def noRetention (stamp : Tick) : RetainedIntent := ⟨sourced.id,clause.clause,clause.declarant,stamp,.no⟩
private def retained : RetainedIntent := {noRetention stamp with anotherIntentForTheConcreteDisposition := .yes}
private def withdrawalRight : RightCase := ⟨original.agreement,.first,.entireContract,580,.yes⟩
private def reserved : Ground := .retained ⟨sourced.id,"Vorbehalt R48",.yes⟩
private def notice : PersonalNotice := ⟨original.testator,⟨"Rücktritt G31",570,.yes⟩,.yes,.yes,.yes,
  {jointNotarialRecording := .yes,judicialSettlement := .no},.yes,
  .separatelyExamined "Rücktritt G31" original.counterparty ⟨"Zugang G32",580,.yes⟩ .yes,.yes⟩
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 21000
set_option maxHeartbeats 49000000

theorem although_present_in_the_contract_the_unilateral_clause_follows_ordinary_testamentary_revocation :
    unilateral.permitted.established && (unilateral.revokedAsInATestament cancellation).established &&
    ({unilateral with clause.mode := .contractual .yes}.revokedAsInATestament cancellation).established false &&
    ({unilateral with clause.clause := "Andere einseitige Verfügung"}.revokedAsInATestament cancellation).established false &&
    ({unilateral with independentlyKnownAsPermittedByWill := .no}.permitted).established false := by decide

theorem the_contractual_cancellation_of_one_clause_can_also_cancel_only_the_separately_identified_unilateral_clause :
    (additional.cancels unilateral).established &&
    ({additional with unilateralClause := "Anderer Einzeltext"}.cancels unilateral).established false &&
    ({additional with agreement.newAgreement.ordinary := none}.cancels unilateral).established false &&
    openGuard ({additional with scopeOfThisCancellationEstablished := .unknown}.cancels unilateral) := by decide

theorem automatic_cessation_requires_whole_contract_cancellation_and_no_contrary_intent_for_this_clause :
    (unilateral.lapses (.byAgreement fullRescission) (some (noRetention stamp))).established &&
    (unilateral.lapses (.byAgreement selectiveRescission) (some (noRetention stamp))).established false &&
    (unilateral.lapses (.byAgreement fullRescission) (some retained)).established false &&
    openGuard (unilateral.lapses (.byAgreement fullRescission) none) &&
    (unilateral.lapses (.byEntireWithdrawal withdrawalRight notice reserved) (some (noRetention 580))).established := by decide

private def row (id description : String) (results : List (Branch String)) : PackageCase :=
  ⟨"ICU-" ++ id,description,results,some sourced.asOf,[],
    ["Die einseitige Verfügung im Erbvertrag wird als eigener Rechtsgegenstand geprüft."]⟩

def cases : List PackageCase := [
  row "DEPENDENT-ONLY-ON-TESTAMENTARY-RULES" "Die einseitige Testamentsvollstreckerbestellung steht im Erbvertrag und wird später durch ein eigenes Testament widerrufen."
    (unilateral.findings (some cancellation)),
  row "NOT-A-UNILATERAL-CLAUSE" "Die Anordnung ist für die konkret geprüfte Befundzeile ausdrücklich als vertragsmäßig vorgegeben."
    ({unilateral with clause.mode := .contractual .yes}).findings,
  row "ADDITIONAL-AGREED-CANCELLATION" "Ein späterer notarieller Aufhebungsvertrag hebt ein konkret bezeichnetes Vertragsvermächtnis und zugleich die einseitige Bestellung auf."
    [additional.finding unilateral],
  row "ADDITIONAL-CANCELLATION-EXTENT-OPEN" "Die vertragliche Aufhebung des Vermächtnisses ist belegt. Es ist offen, ob der Aufhebungsvertrag auch die bezeichnete einseitige Anordnung erfasst."
    [({additional with scopeOfThisCancellationEstablished := .unknown}).finding unilateral],
  row "LAPSES-WITH-ENTIRE-CONTRACT" "Durch einen wirksamen späteren Vertrag wird die gesamte Urkunde aufgehoben. Der Erblasser wollte die einseitige Bestimmung bei diesem Vorgang nicht aufrechterhalten."
    (unilateral.lapseFindings (.byAgreement fullRescission) (some (noRetention stamp))),
  row "PERSISTS-DESPITE-ENTIRE-CANCELLATION" "Die genaue einseitige Verfügung sollte nach dem rechtlich festgestellten Willen trotz vollständiger Aufhebung der Urkunde fortgelten."
    (unilateral.lapseFindings (.byAgreement fullRescission) (some retained)),
  row "PARTIAL-CONTRACTUAL-CANCELLATION" "Die durch Vertrag bewirkte Aufhebung betrifft nur eine bezeichnete andere Vertragsverfügung."
    (unilateral.lapseFindings (.byAgreement selectiveRescission) (some (noRetention stamp))),
  row "LAPSES-AFTER-ENTIRE-WITHDRAWAL" "Der persönlich ausgeübte, wirksam vorbehaltene Rücktritt hebt den ganzen Erbvertrag auf. Fortgeltung der einseitigen Klausel ist ausdrücklich verneint."
    (unilateral.lapseFindings (.byEntireWithdrawal withdrawalRight notice reserved) (some (noRetention 580)))]

end Examples

def package : Package := ⟨"unilateral-inheritance-contract-dispositions",
  "Einseitige Verfügungen im Erbvertrag nach § 2299 BGB",Examples.cases⟩

end GermanLegalLean.BGB.UnilateralInheritanceContractDispositions
