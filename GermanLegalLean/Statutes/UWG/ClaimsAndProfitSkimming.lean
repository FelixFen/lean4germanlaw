import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.UWG.ClaimsAndProfitSkimming

open BGB (Branch Package PackageCase)

abbrev removalSource := "uwg.8.1.removal-and-injunction"
abbrev imminentSource := "uwg.8.1.2.injunction-if-breach-imminent"
abbrev ownerSource := "uwg.8.2.owner-liable-for-employee-or-agent"
abbrev competitorStandingSource := "uwg.8.3.1.competitor-standing"
abbrev businessAssociationSource := "uwg.8.3.2.business-association-standing"
abbrev consumerAssociationSource := "uwg.8.3.3.consumer-association-standing"
abbrev chamberUnionSource := "uwg.8.3.4.chamber-and-union-standing"
abbrev competitorDamagesSource := "uwg.9.1.damages-to-competitors"
abbrev consumerDamagesSource := "uwg.9.2.consumer-damages"
abbrev excludedActsSource := "uwg.9.2.2.excluded-acts-no-consumer-damages"
abbrev pressSource := "uwg.9.3.press-liability-only-if-intentional"
abbrev profitSource := "uwg.10.1.profit-skimming-to-federal-budget"
abbrev creditingSource := "uwg.10.2.crediting-payments-to-third-parties"

inductive ClaimantKind where
  | competitor
  | businessAssociation
  | consumerAssociation
  | chamberOrUnion
  deriving Repr, DecidableEq, BEq

structure Claim where
  subject : String := "Kläger K"
  defendant : String := "Beklagter B"
  claimantKind : ClaimantKind := .competitor
  unlawfulAct37 : Evidence := .unknown
  unlawfulAct3 : Evidence := .unknown
  repetitionRisk : Evidence := .unknown
  breachImminent : Evidence := .unknown
  employeeCommitted : Evidence := .unknown
  sellsNotInsignificantAndNotOnlyOccasionally : Evidence := .unknown
  listedBusinessAssociation : Evidence := .unknown
  memberInterestsAffected : Evidence := .unknown
  listedConsumerAssociation : Evidence := .unknown
  actsWithinStatutoryTasks : Evidence := .unknown
  intentionalOrNegligent : Evidence := .unknown
  intentionalOrNegligentConsumer : Evidence := .unknown
  intentional : Evidence := .unknown
  grossNegligentOrIntentional : Evidence := .unknown
  causedConsumerOtherDecision37 : Evidence := .unknown
  actWithinExcludedCatalogue : Evidence := .unknown
  profitFromManyBuyersCents : Nat := 0
  creditedPaymentsCents : Nat := 0
  profitEstablishedByCourt : Evidence := .unknown
  deriving Repr

/-- Abzuschöpfender Gewinn in Cent: erzielter Gewinn abzüglich der auf den Gewinn
    anzurechnenden Leistungen (§ 10 Abs. 2), natürliche Subtraktion. -/
def Claim.skimmedCents (c : Claim) : Nat :=
  c.profitFromManyBuyersCents - c.creditedPaymentsCents

def Claim.removalInjunction (c : Claim) : Guard := .all [
  .fact "Die geschäftliche Handlung ist nach § 3 oder § 7 unzulässig"
    c.unlawfulAct37 [removalSource],
  .fact "Bei Wiederholungsgefahr kann der Handelnde auf Unterlassung in Anspruch genommen werden"
    c.repetitionRisk [removalSource]]

def Claim.injunctionImminent (c : Claim) : Guard := .all [
  .fact "Die drohende Zuwiderhandlung wäre nach § 3 oder § 7 unzulässig"
    c.unlawfulAct37 [imminentSource],
  .fact "Eine derartige Zuwiderhandlung gegen § 3 oder § 7 droht"
    c.breachImminent [imminentSource]]

def Claim.ownerLiable (c : Claim) : Guard := .all [
  .fact "Die Zuwiderhandlung wurde in einem Unternehmen von einem Mitarbeiter oder Beauftragten begangen"
    c.employeeCommitted [ownerSource]]

def Claim.standing (c : Claim) : Guard := Guard.any [
  .all [
    .check "Der Anspruchsberechtigte ist ein Mitbewerber"
      (c.claimantKind == .competitor),
    .fact "Der Mitbewerber vertreibt oder nachfragt Waren oder Dienstleistungen in nicht unerheblichem Maße und nicht nur gelegentlich"
      c.sellsNotInsignificantAndNotOnlyOccasionally [competitorStandingSource]],
  .all [
    .check "Der Anspruchsberechtigte ist ein rechtsfähiger Verband zur Förderung gewerblicher oder selbstständiger beruflicher Interessen"
      (c.claimantKind == .businessAssociation),
    .fact "Der Verband ist in der Liste der qualifizierten Wirtschaftsverbände nach § 8b eingetragen, soweit ihm eine erhebliche Zahl von Unternehmern angehört, die Waren oder Dienstleistungen gleicher oder verwandter Art auf demselben Markt vertreiben"
      c.listedBusinessAssociation [businessAssociationSource],
    .fact "Die Zuwiderhandlung berührt die Interessen der Mitglieder des Verbands"
      c.memberInterestsAffected [businessAssociationSource]],
  .all [
    .check "Der Anspruchsberechtigte ist ein qualifizierter Verbraucherverband"
      (c.claimantKind == .consumerAssociation),
    .fact "Der qualifizierte Verbraucherverband ist in der Liste nach § 4 des Unterlassungsklagengesetzes eingetragen"
      c.listedConsumerAssociation [consumerAssociationSource]],
  .all [
    .check "Der Anspruchsberechtigte ist eine Industrie- und Handelskammer, eine nach der Handwerksordnung errichtete Organisation, eine andere berufsständische Körperschaft des öffentlichen Rechts oder eine Gewerkschaft"
      (c.claimantKind == .chamberOrUnion),
    .fact "Die Stelle handelt im Rahmen der Erfüllung ihrer Aufgaben (bei Gewerkschaften: bei der Vertretung selbstständiger beruflicher Interessen)"
      c.actsWithinStatutoryTasks [chamberUnionSource]]]

def Claim.competitorDamages (c : Claim) : Guard := .all [
  .fact "Die geschäftliche Handlung ist nach § 3 oder § 7 unzulässig"
    c.unlawfulAct37 [competitorDamagesSource],
  .fact "Die geschäftliche Handlung wurde vorsätzlich oder fahrlässig vorgenommen"
    c.intentionalOrNegligent [competitorDamagesSource]]

def Claim.consumerDamages (c : Claim) : Guard := .all [
  .fact "Die geschäftliche Handlung ist nach § 3 unzulässig"
    c.unlawfulAct3 [consumerDamagesSource],
  .fact "Die geschäftliche Handlung wurde vorsätzlich oder fahrlässig vorgenommen"
    c.intentionalOrNegligentConsumer [consumerDamagesSource],
  .fact "Verbraucher wurden hierdurch zu einer geschäftlichen Entscheidung veranlasst, die sie andernfalls nicht getroffen hätten"
    c.causedConsumerOtherDecision37 [consumerDamagesSource],
  .deny (.fact "Es handelt sich um eine unlautere geschäftliche Handlung nach den §§ 3a, 4 und 6 sowie nach den Nummern 23e und 32 des Anhangs"
    c.actWithinExcludedCatalogue [excludedActsSource])]

def Claim.pressOnlyIntentional (c : Claim) : Guard := .all [
  .fact "Die Zuwiderhandlung durch eine verantwortliche Person einer periodischen Druckschrift war vorsätzlich"
    c.intentional [pressSource]]

def Claim.profitSkimming (c : Claim) : Guard := .all [
  .fact "Die geschäftliche Handlung ist nach § 3 oder § 7 unzulässig"
    c.unlawfulAct37 [profitSource],
  .fact "Die geschäftliche Handlung wurde vorsätzlich oder grob fahrlässig vorgenommen"
    c.grossNegligentOrIntentional [profitSource],
  .fact "Hierdurch wurde zu Lasten einer Vielzahl von Abnehmern ein Gewinn erzielt (gerichtlich festgestellt)"
    c.profitEstablishedByCourt [profitSource]]

def removalRule (c : Claim) : Branch String :=
  ⟨"uwg-8-removal-injunction", [removalSource], c.subject,
    "Beseitigung und bei Wiederholungsgefahr Unterlassung (§ 8 Abs. 1 Satz 1)",
    c.removalInjunction, none⟩

def injunctionImminentRule (c : Claim) : Branch String :=
  ⟨"uwg-8-injunction-imminent", [imminentSource], c.subject,
    "Unterlassung, wenn eine Zuwiderhandlung gegen § 3 oder § 7 droht (§ 8 Abs. 1 Satz 2)",
    c.injunctionImminent, none⟩

def ownerLiableRule (c : Claim) : Branch String :=
  ⟨"uwg-8-owner-liable", [ownerSource], c.defendant,
    "Unterlassungs- und Beseitigungsanspruch auch gegen den Inhaber des Unternehmens (§ 8 Abs. 2)",
    c.ownerLiable, none⟩

def standingRule (c : Claim) : Branch String :=
  ⟨"uwg-8-standing",
    [competitorStandingSource, businessAssociationSource, consumerAssociationSource, chamberUnionSource],
    c.subject,
    "Anspruchsberechtigung nach § 8 Abs. 3",
    c.standing, none⟩

def competitorDamagesRule (c : Claim) : Branch String :=
  ⟨"uwg-9-competitor-damages", [competitorDamagesSource], c.subject,
    "Schadensersatz an Mitbewerber (§ 9 Abs. 1)",
    c.competitorDamages, none⟩

def consumerDamagesRule (c : Claim) : Branch String :=
  ⟨"uwg-9-consumer-damages", [consumerDamagesSource, excludedActsSource], c.subject,
    "Schadensersatz an Verbraucher (§ 9 Abs. 2), ausgenommen Handlungen nach §§ 3a, 4 und 6 sowie Anhang Nrn. 23e und 32 (§ 9 Abs. 2 Satz 2)",
    c.consumerDamages, none⟩

def pressLiabilityRule (c : Claim) : Branch String :=
  ⟨"uwg-9-press-intentional", [pressSource], c.subject,
    "Schadensersatz gegen verantwortliche Personen periodischer Druckschriften nur bei vorsätzlicher Zuwiderhandlung (§ 9 Abs. 3)",
    c.pressOnlyIntentional, none⟩

def profitSkimmingRule (c : Claim) : Branch String :=
  ⟨"uwg-10-profit-skimming", [profitSource, creditingSource], c.subject,
    s!"Herausgabe des Gewinns an den Bundeshaushalt in Höhe von {c.skimmedCents} Cent (erzielter Gewinn {c.profitFromManyBuyersCents} Cent abzüglich anzurechnender Leistungen {c.creditedPaymentsCents} Cent, § 10 Abs. 1 und 2)",
    c.profitSkimming, none⟩

def Claim.findings (c : Claim) : List (Branch String) :=
  [removalRule c, injunctionImminentRule c, ownerLiableRule c, standingRule c,
    competitorDamagesRule c, consumerDamagesRule c, pressLiabilityRule c, profitSkimmingRule c]

namespace Examples

private def base : Claim := { subject := "Kläger K", defendant := "Beklagte B" }

private def removalSupported : Claim :=
  { base with unlawfulAct37 := .yes, repetitionRisk := .yes }

private def imminentSupported : Claim :=
  { base with unlawfulAct37 := .yes, breachImminent := .yes }

private def ownerSupported : Claim :=
  { base with employeeCommitted := .yes }

private def standingCompetitor : Claim :=
  { base with claimantKind := .competitor, sellsNotInsignificantAndNotOnlyOccasionally := .yes }

private def standingBusinessAssociation : Claim :=
  { base with claimantKind := .businessAssociation, listedBusinessAssociation := .yes, memberInterestsAffected := .yes }

private def standingConsumerAssociation : Claim :=
  { base with claimantKind := .consumerAssociation, listedConsumerAssociation := .yes }

private def standingChamberOrUnion : Claim :=
  { base with claimantKind := .chamberOrUnion, actsWithinStatutoryTasks := .yes }

private def competitorDamagesSupported : Claim :=
  { base with unlawfulAct37 := .yes, intentionalOrNegligent := .yes }

private def competitorDamagesNoFault : Claim :=
  { base with unlawfulAct37 := .yes, intentionalOrNegligent := .no }

private def consumerDamagesSupported : Claim :=
  { base with unlawfulAct3 := .yes, intentionalOrNegligentConsumer := .yes, causedConsumerOtherDecision37 := .yes, actWithinExcludedCatalogue := .no }

private def consumerDamagesExcluded : Claim :=
  { consumerDamagesSupported with actWithinExcludedCatalogue := .yes }

private def pressIntentional : Claim :=
  { base with intentional := .yes, intentionalOrNegligent := .yes, unlawfulAct37 := .yes }

private def pressNegligent : Claim :=
  { base with intentional := .no, intentionalOrNegligent := .yes, unlawfulAct37 := .yes }

private def profitSupported : Claim :=
  { base with claimantKind := .businessAssociation, unlawfulAct37 := .yes, grossNegligentOrIntentional := .yes, profitEstablishedByCourt := .yes, profitFromManyBuyersCents := 100000, creditedPaymentsCents := 25000 }

private def profitOpen : Claim :=
  { profitSupported with profitEstablishedByCourt := .unknown }

private def openBranch (branch : Branch String) : Bool :=
  !branch.supported && !branch.guard.established false

theorem skimmedCentsArithmetic :
    profitSupported.skimmedCents = 75000 ∧
    ({ base with profitFromManyBuyersCents := 25000, creditedPaymentsCents := 25000 } : Claim).skimmedCents = 0 ∧
    ({ base with profitFromManyBuyersCents := 25000, creditedPaymentsCents := 100000 } : Claim).skimmedCents = 0 ∧
    ({ base with profitFromManyBuyersCents := 0, creditedPaymentsCents := 0 } : Claim).skimmedCents = 0 := by decide

theorem removalAndImminentCases :
    (removalRule removalSupported).supported = true ∧
    (removalRule { removalSupported with repetitionRisk := .no }).supported = false ∧
    (removalRule { removalSupported with repetitionRisk := .no }).guard.established false = true ∧
    openBranch (removalRule { removalSupported with repetitionRisk := .unknown }) = true ∧
    (injunctionImminentRule imminentSupported).supported = true ∧
    (injunctionImminentRule { imminentSupported with breachImminent := .no }).supported = false ∧
    (injunctionImminentRule { imminentSupported with breachImminent := .no }).guard.established false = true ∧
    openBranch (injunctionImminentRule { imminentSupported with breachImminent := .unknown }) = true := by decide

theorem ownerLiableCases :
    (ownerLiableRule ownerSupported).supported = true ∧
    (ownerLiableRule { ownerSupported with employeeCommitted := .no }).supported = false ∧
    (ownerLiableRule { ownerSupported with employeeCommitted := .no }).guard.established false = true ∧
    openBranch (ownerLiableRule { ownerSupported with employeeCommitted := .unknown }) = true := by decide

theorem standingCases :
    (standingRule standingCompetitor).supported = true ∧
    (standingRule standingBusinessAssociation).supported = true ∧
    (standingRule standingConsumerAssociation).supported = true ∧
    (standingRule standingChamberOrUnion).supported = true ∧
    (standingRule { base with claimantKind := .consumerAssociation, sellsNotInsignificantAndNotOnlyOccasionally := .yes }).supported = false ∧
    openBranch (standingRule { base with claimantKind := .competitor }) = true ∧
    (standingRule { standingCompetitor with sellsNotInsignificantAndNotOnlyOccasionally := .no }).supported = false := by decide

theorem competitorDamagesCases :
    (competitorDamagesRule competitorDamagesSupported).supported = true ∧
    (competitorDamagesRule competitorDamagesNoFault).supported = false ∧
    (competitorDamagesRule competitorDamagesNoFault).guard.established false = true ∧
    openBranch (competitorDamagesRule { competitorDamagesSupported with intentionalOrNegligent := .unknown }) = true := by decide

theorem consumerDamagesCases :
    (consumerDamagesRule consumerDamagesSupported).supported = true ∧
    (consumerDamagesRule consumerDamagesExcluded).supported = false ∧
    (consumerDamagesRule consumerDamagesExcluded).guard.established false = true ∧
    openBranch (consumerDamagesRule { consumerDamagesSupported with actWithinExcludedCatalogue := .unknown }) = true := by decide

theorem pressLiabilityCases :
    (pressLiabilityRule pressIntentional).supported = true ∧
    (pressLiabilityRule pressNegligent).supported = false ∧
    (pressLiabilityRule pressNegligent).guard.established false = true ∧
    openBranch (pressLiabilityRule { pressIntentional with intentional := .unknown }) = true := by decide

theorem profitSkimmingCases :
    (profitSkimmingRule profitSupported).supported = true ∧
    profitSupported.skimmedCents = 75000 ∧
    (profitSkimmingRule profitOpen).supported = false ∧
    openBranch (profitSkimmingRule profitOpen) = true ∧
    (profitSkimmingRule { profitSupported with grossNegligentOrIntentional := .no }).supported = false ∧
    (profitSkimmingRule { profitSupported with grossNegligentOrIntentional := .no }).guard.established false = true := by decide

private def demo (id description : String) (c : Claim) : PackageCase :=
  ⟨"uwg-" ++ id, description, c.findings, none, [],
    ["Die Unzulässigkeit nach § 3 oder § 7 bzw. nach § 3, das Verschulden, die Drohung einer Zuwiderhandlung, der Ausschlusskatalog des § 9 Abs. 2 Satz 2, die Berechtigung des Anspruchsstellers und die Gewinnfeststellung sind als Prämissen angegeben; Geldbeträge sind Eingaben in Cent."]⟩

def cases : List PackageCase := [
  demo "8-removal-and-injunction" "Eine nach § 3 oder § 7 unzulässige geschäftliche Handlung liegt vor; Wiederholungsgefahr besteht."
    removalSupported,
  demo "8-injunction-if-breach-imminent" "Eine Zuwiderhandlung gegen § 3 oder § 7 droht."
    imminentSupported,
  demo "8-owner-liable" "Ein Mitarbeiter des Unternehmens hat die Zuwiderhandlung begangen; der Inhaber haftet mit."
    ownerSupported,
  demo "8-standing-competitor" "Ein Mitbewerber, der Waren in nicht unerheblichem Maße und nicht nur gelegentlich vertreibt, macht Ansprüche geltend."
    standingCompetitor,
  demo "8-standing-business-association" "Ein eingetragener qualifizierter Wirtschaftsverband macht Ansprüche geltend; die Interessen seiner Mitglieder sind berührt."
    standingBusinessAssociation,
  demo "8-standing-consumer-association" "Ein in der Liste nach § 4 Unterlassungsklagengesetz eingetragener qualifizierter Verbraucherverband macht Ansprüche geltend."
    standingConsumerAssociation,
  demo "8-standing-chamber-or-union" "Eine Industrie- und Handelskammer macht im Rahmen der Erfüllung ihrer Aufgaben Ansprüche geltend."
    standingChamberOrUnion,
  demo "9-competitor-damages" "Vorsätzlich oder fahrlässig wurde eine nach § 3 oder § 7 unzulässige Handlung vorgenommen; Mitbewerber verlangen Schadensersatz."
    competitorDamagesSupported,
  demo "9-competitor-damages-no-fault" "Die unzulässige Handlung wurde ohne Verschulden vorgenommen; ein Schadensersatzanspruch scheitert am fehlenden Verschulden."
    competitorDamagesNoFault,
  demo "9-consumer-damages" "Verbraucher wurden zu einer andernfalls nicht getroffenen geschäftlichen Entscheidung veranlasst; der Ausschlusskatalog liegt nicht vor."
    consumerDamagesSupported,
  demo "9-consumer-damages-excluded" "Die Handlung fällt unter den Ausschlusskatalog des § 9 Abs. 2 Satz 2 (§§ 3a, 4, 6; Anhang Nrn. 23e, 32)."
    consumerDamagesExcluded,
  demo "9-press-intentional" "Eine verantwortliche Person einer periodischen Druckschrift hat vorsätzlich zuwidergehandelt."
    pressIntentional,
  demo "9-press-negligent" "Eine verantwortliche Person einer periodischen Druckschrift hat nur fahrlässig zuwidergehandelt; Schadensersatz scheitert am fehlenden Vorsatz."
    pressNegligent,
  demo "10-profit-skimming" "Zu Lasten einer Vielzahl von Abnehmern wurde ein Gewinn von 100.000 Cent erzielt; 25.000 Cent wurden an Dritte oder den Staat geleistet."
    profitSupported,
  demo "10-profit-open" "Ob durch die Zuwiderhandlung zu Lasten einer Vielzahl von Abnehmern ein Gewinn erzielt wurde, ist offen."
    profitOpen
]

end Examples

def package : Package := ⟨"claims-and-profit-skimming", "Beseitigung, Unterlassung, Schadensersatz und Gewinnabschöpfung (§§ 8–10 UWG)", Examples.cases⟩

end GermanLegalLean.UWG.ClaimsAndProfitSkimming
