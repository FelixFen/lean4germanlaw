import GermanLegalLean.Statutes.BGB.InstalmentDeliveryContracts

namespace GermanLegalLean.BGB.ConsumerCreditMandatoryProtection

open AvoidanceGrounds (Moment Observation)
open ConsumerLoanScope (Assessment)
open LoanObligations (LoanRef)

abbrev departureSource := "bgb.512.1.consumer-detrimental-departures-barred"
abbrev evasionSource := "bgb.512.2.other-designs-do-not-displace-protection"

private def fact (source label : String) (evidence : Evidence) : Guard :=
  .fact label evidence [source]

def sameTime (left right : Moment) : Bool :=
  left.noLaterThan right && right.noLaterThan left

/-- Der genaue Teil der Vorschrift gehört zur Prüfkennung. Die Paragraphengrenze
    und die im Pin vorhandenen Buchstabenzusätze sind gesetzlich begrenzt. -/
structure CreditProvision where
  paragraphNumber : Nat
  suffix : String := ""
  part : String
  deriving BEq, Repr

def CreditProvision.label (p : CreditProvision) : String :=
  s!"§ {p.paragraphNumber}{p.suffix} {p.part}"

def CreditProvision.inProtectionRange (p : CreditProvision) : Bool :=
  if p.suffix.isEmpty then 491 ≤ p.paragraphNumber && p.paragraphNumber ≤ 511 && p.paragraphNumber != 509
  else match p.paragraphNumber with
    | 491 | 497 | 504 => p.suffix == "a"
    | 492 => p.suffix == "a" || p.suffix == "b"
    | 505 => ["a", "b", "c", "d", "e"].contains p.suffix
    | _ => false

def CreditProvision.inStartupRange (p : CreditProvision) : Bool :=
  p.inProtectionRange || (p.paragraphNumber == 512 && p.suffix.isEmpty)

structure ProtectionRef where
  contract : LoanRef
  provision : CreditProvision
  deriving BEq, Repr

def ProtectionRef.subject (r : ProtectionRef) : String :=
  s!"{r.contract.loan} · {r.contract.borrower} · {r.provision.label}"

def deliveryWriting : CreditProvision := ⟨510, "", "Abs. 1 Satz 1"⟩

structure TargetAssessment where
  reference : ProtectionRef
  testedAt : Moment
  wouldProtectConsumerWithoutDepartureOrEvasion : Evidence := .unknown
  deriving Repr

inductive Basis where
  | reviewed (assessment : TargetAssessment)
  | deliveryForm (facts : InstalmentDeliveryContracts.DeliveryCase)
      (retrieval : Assessment InstalmentDeliveryContracts.RetrievalFile)
  | unknown | disputed
  deriving Repr

structure ProtectionCase where
  reference : ProtectionRef
  atTime : Moment
  asOf : Moment
  legalTimeEstablished : Evidence := .unknown
  appropriateTemporalScope : Evidence := .unknown
  basis : Basis := .unknown
  deriving Repr

def ProtectionCase.core (c : ProtectionCase) (src : String) : Guard :=
  let r := c.reference
  .all [
    .check "Geschäft, Adressaten und konkret geprüfter Teil der Schutzvorschrift sind zugeordnet"
      (!r.contract.loan.isEmpty && !r.contract.lender.isEmpty && !r.contract.borrower.isEmpty &&
        r.contract.lender != r.contract.borrower && !r.provision.part.isEmpty),
    .check "Der geprüfte Absatz gehört zu einer im Pin vorhandenen Vorschrift der §§ 491 bis 511"
      r.provision.inProtectionRange,
    fact src "Der für die Schutzfrage maßgebliche Geschäftszeitpunkt ist positiv belegt" c.legalTimeEstablished,
    if c.legalTimeEstablished == .yes then
      .check "Der maßgebliche Vorgang liegt im geprüften Zeitraum ab 20. November 2026"
        (ConsumerLoanScope.reformCutoff.noLaterThan c.atTime && c.atTime.noLaterThan c.asOf)
    else .top,
    fact src "Die gepinnte Vorschrift ist für genau diese Gestaltung zeitlich einschlägig"
      c.appropriateTemporalScope]

def ProtectionCase.targetApplies (c : ProtectionCase) (src : String) : Guard := .all [c.core src,
  match c.basis with
  | .reviewed assessment =>
    if assessment.reference == c.reference && c.legalTimeEstablished == .yes &&
        sameTime assessment.testedAt c.atTime then
      fact src "Gerade diese Schutzregel würde nach eigenständiger Prüfung ohne die beanstandete Abrede oder Gestaltung greifen"
        assessment.wouldProtectConsumerWithoutDepartureOrEvasion
    else fact src "Sachliche und zeitliche Zuordnung der rechtlichen Schutzprüfung bleibt offen" .unknown
  | .deliveryForm terms retrieval =>
    if terms.ref == c.reference.contract && c.reference.provision == deliveryWriting &&
        c.legalTimeEstablished == .yes && sameTime c.atTime terms.concluded && sameTime c.asOf terms.asOf then
      terms.writingRequired retrieval
    else fact src "Schriftformprüfung ist für dieselbe Regel, dieselben Parteien und genau diesen Abschluss noch zuzuordnen" .unknown
  | .unknown => fact src "Voraussetzungen der konkret bezeichneten Schutzregel" .unknown
  | .disputed => fact src "Einschlägigkeit der konkret bezeichneten Schutzregel ist streitig" .disputed]

structure Intervention where
  reference : ProtectionRef
  instrument : String
  occurred : Observation
  concernsThisContractAndParties : Evidence := .unknown
  deriving Repr

def Intervention.identified (i : Intervention) (c : ProtectionCase) (src : String) : Guard :=
  if i.reference != c.reference then fact src "Abrede oder Gestaltung betrifft eine andere Akte oder Schutzregel" .unknown
  else .all [
    if i.instrument.isEmpty then fact src "Konkret beanstandete Abrede oder Gestaltung ist noch zu bezeichnen" .unknown
    else .top,
    i.occurred.seen c.asOf "Die zugeordnete Abrede oder Gestaltung ist vorgenommen" [src],
    fact src "Vorgang verändert die konkret geprüfte Vertragsbeziehung zwischen diesen Parteien"
      i.concernsThisContractAndParties]

structure Departure where
  specific : Intervention
  actuallyAgreedDeparture : Evidence := .unknown
  worsensPositionUnderThisProtection : Evidence := .unknown
  lawOtherwiseAllowsThisDeparture : Evidence := .unknown
  deriving Repr

def Departure.barred (d : Departure) (c : ProtectionCase) : Guard := .all [
  c.targetApplies departureSource, d.specific.identified c departureSource,
  fact departureSource "Die Parteien haben die konkrete Abweichung von der Schutzregel vereinbart"
    d.actuallyAgreedDeparture,
  fact departureSource "Die bezeugte Abrede verschlechtert die Stellung des Verbrauchers gerade nach dieser Vorschrift"
    d.worsensPositionUnderThisProtection,
  .deny (fact departureSource "Eine andere gesetzliche Bestimmung lässt diese konkrete Abweichung zu"
    d.lawOtherwiseAllowsThisDeparture)]

structure Evasion where
  specific : Intervention
  isAlternativeDesign : Evidence := .unknown
  legallyCircumventsThisPreciseProtection : Evidence := .unknown
  deriving Repr

def Evasion.retainedProtection (e : Evasion) (c : ProtectionCase) : Guard := .all [
  c.targetApplies evasionSource, e.specific.identified c evasionSource,
  fact evasionSource "Anderweitige vertragliche oder tatsächliche Gestaltung für dieses Geschäft ist belegt"
    e.isAlternativeDesign,
  fact evasionSource "Die konkrete Gestaltung umgeht nach zugeordneter rechtlicher Prüfung diese Schutzregel"
    e.legallyCircumventsThisPreciseProtection]

def departureRule (c : ProtectionCase) (d : Departure) : Branch String :=
  let g := d.barred c
  ⟨"mandatory-credit-detrimental-departure-barred",[departureSource],c.reference.subject,
    "Die nachteilige Abweichung von der konkret einschlägigen Schutzregel ist nach § 512 Satz 1 BGB unzulässig.",
    g,if g.established then d.specific.occurred.when?.bind Moment.tick? else none⟩

def circumventionRule (c : ProtectionCase) (e : Evasion) : Branch String :=
  let g := e.retainedProtection c
  ⟨"mandatory-credit-evasion-preserves-this-rule",[evasionSource],c.reference.subject,
    "Die konkret bezeichnete Schutzregel ist auch auf die ihr zugeordnete Umgehungsgestaltung anzuwenden.",
    g,if g.established then e.specific.occurred.when?.bind Moment.tick? else none⟩

namespace Examples

open InstalmentDeliveryContracts.Examples (together m)

private def key : ProtectionRef := ⟨together.ref, deliveryWriting⟩
private def c : ProtectionCase := ⟨key,m 3,m 20,.yes,.yes,.deliveryForm together (.absent .yes)⟩
private def waiveForm : Intervention := ⟨key,"Ausschluss der gesetzlich gebotenen Schriftform",.occurred (m 3),.yes⟩
private def departure : Departure := ⟨waiveForm,.yes,.yes,.no⟩
private def sideArrangement : Evasion := ⟨{ waiveForm with instrument := "Zusammengehöriger Verkauf formal aufgeteilt" },.yes,.yes⟩
private def wrongTransaction : Departure := { departure with specific := { waiveForm with reference :=
    { key with contract := { key.contract with loan := "Anderer Vertrag" } } } }
private def reviewed (p : CreditProvision) : ProtectionCase :=
  let reference : ProtectionRef := {key with provision := p}
  { c with reference, basis := .reviewed ⟨reference,m 3,.yes⟩ }
private def below : ProtectionCase := reviewed ⟨490,"","Abs. 1"⟩
private def abolished : ProtectionCase := reviewed ⟨509,"","Satz 1"⟩
private def after : ProtectionCase := reviewed ⟨512,"","Satz 1"⟩
private def opens (result : Branch String) : Bool := !result.supported && !result.guard.established false

set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

theorem aDepartureRequiresApplicableProtectionDisadvantageAndNoLegalPermission :
    (departureRule c departure).supported = true ∧
    (departureRule c { departure with worsensPositionUnderThisProtection := .no }).guard.established false = true ∧
    (departureRule c { departure with lawOtherwiseAllowsThisDeparture := .yes }).guard.established false = true ∧
    opens (departureRule c { departure with lawOtherwiseAllowsThisDeparture := .unknown }) = true ∧
    opens (departureRule c wrongTransaction) = true := by decide

theorem onlyTheIdentifiedProtectionAgainstTheEstablishedEvasionIsRetained :
    (circumventionRule c sideArrangement).supported = true ∧
    (circumventionRule c { sideArrangement with legallyCircumventsThisPreciseProtection := .no }).guard.established false = true ∧
    opens (circumventionRule c { sideArrangement with specific := { waiveForm with reference :=
      { key with provision := ⟨510,"","Abs. 3"⟩ } } }) = true ∧
    opens (circumventionRule { c with legalTimeEstablished := .unknown } sideArrangement) = true := by decide

theorem theCurrentRangeChecksExactLimitsAndExistingSuffixes :
    (departureRule below departure).guard.established false = true ∧
    (departureRule abolished departure).guard.established false = true ∧
    (departureRule after departure).guard.established false = true ∧
    (⟨491,"a","Abs. 2"⟩ : CreditProvision).inProtectionRange = true ∧
    (⟨505,"e","Satz 1"⟩ : CreditProvision).inProtectionRange = true ∧
    (⟨511,"a","Abs. 1"⟩ : CreditProvision).inProtectionRange = false := by decide

private def demo (id description : String) (result : Branch String) : PackageCase :=
  ⟨"KS-" ++ id,description,[result],c.asOf.tick?,[],
    ["Gegenstand ist das konkrete Abweichungsverbot oder die Fortgeltung der umgangenen Regel. Weitere Wirkungen werden anhand der Zielnorm geprüft."]⟩

def package : Package := {
  id := "consumer-credit-mandatory-protection",
  title := "§ 512 BGB: Abweichung und Umgehung konkret einschlägiger Verbraucherschutzregeln",
  cases := [
    demo "SCHRIFTFORMABREDE-ZUM-NACHTEIL" "Die aus § 510 ermittelte Schriftform wird im konkreten Ratenlieferungsvertrag zum Nachteil des Verbrauchers abbedungen. Eine gesetzliche Öffnung ist geprüft und ausgeschlossen."
      (departureRule c departure),
    demo "KEIN-NACHTEIL" "Für die genau bezeichnete Abrede steht fest, dass sie die durch die geprüfte Regel gewährte Stellung des Verbrauchers nicht verschlechtert."
      (departureRule c { departure with worsensPositionUnderThisProtection := .no }),
    demo "GESETZLICHE-OEFFNUNG-GEPRUEFT" "Eine für die konkrete Klausel einschlägige gesetzliche Ausnahme ist in der Fallannahme positiv beurteilt."
      (departureRule c { departure with lawOtherwiseAllowsThisDeparture := .yes }),
    demo "GESETZLICHE-OEFFNUNG-OFFEN" "Ob eine andere gesetzliche Vorschrift die konkret beanstandete Abrede zulässt, bleibt offen."
      (departureRule c { departure with lawOtherwiseAllowsThisDeparture := .unknown }),
    demo "FREMDER-VERTRAGSBELEG" "Die vorgelegte Abrede betrifft einen anderen Vertrag. Die Einschätzung zu dieser Klausel bleibt offen."
      (departureRule c wrongTransaction),
    demo "ALTGESTALTUNG-UMGEHT-KONKRETE-SCHUTZREGEL" "Die konkret benannte Aufteilung umgeht nach bezeugter rechtlicher Prüfung die für das gemeinsame Geschäft errechnete Schriftform."
      (circumventionRule c sideArrangement),
    demo "UMGEHUNG-OFFEN" "Die Aufteilung ist belegt. Ihre Umgehungswirkung zur konkreten Schutzregel bleibt noch zu beurteilen."
      (circumventionRule c { sideArrangement with legallyCircumventsThisPreciseProtection := .unknown }),
    demo "WEGGEFALLENER-PARAGRAPH" "Der vorgelegte Schutztest beruft sich auf den weggefallenen § 509."
      (departureRule abolished departure)]
}

end Examples

def package : Package := Examples.package

end GermanLegalLean.BGB.ConsumerCreditMandatoryProtection
