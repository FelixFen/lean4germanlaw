import GermanLegalLean.Statutes.BGB.BearerDebtPerformance

namespace GermanLegalLean.BGB.BearerDebtInstrumentCases

open BearerDebtInstruments BearerDebtPerformance
open PerformanceBreach (Occurrence)

private def event (id : String) (time : Tick) : Occurrence := ⟨id,time,.yes⟩
private def reviewed : Tick := 90
private def key : Key := ⟨"Original Nr. IH-4027","Werner","Inhaberversprechen Nr. 4027"⟩
private def bearer : Instrument :=
  ⟨key,event "Wirksame Ausstellung IH-4027" 10,.mechanicalName .yes,.ordinary .yes,
    .money "EUR",.found 50,.yes,.yes,.yes,.yes⟩
private def extraWriting : RequiredSignature := ⟨key,"Eigenhändiger Namenszug auf der Schuldurkunde",.yes,.no⟩
private def specialUnmet : Instrument := {bearer with signatureRules := .special extraWriting}
private def foreignSpecial : Instrument := {bearer with
  signatureRules := .special {extraWriting with key.document := "Fremde Urkunde"}}
private def specialMet : Instrument := {bearer with
  signatureRules := .special {extraWriting with prescribedSignatureCompliedWith := .yes}
  signature := .handwrittenName .yes}
private def issued : Circulation := ⟨key,event "Tatsächliche Ausgabe IH-4027" 34,.withWill .yes,.yes,.unknown⟩
private def stolen : Circulation := {issued with
  route := .withoutWill .theft (event "Urkunde entwendet" 27) .yes .unknown}
private def lost : Circulation := {issued with
  route := .withoutWill .loss (event "Außer Verlust geraten" 23) .yes .unknown}
private def involuntaryDirect := {issued with route := .withoutWill .otherWithoutWill issued.act .yes .yes}
private def death : IssuerEvent :=
  ⟨key,key.issuer,.death,event "Tod nach Ausstellung" 22,.yes,.unknown,.unknown⟩
private def incapacity : IssuerEvent :=
  ⟨key,key.issuer,.lossOfCapacity,event "Geschäftsunfähig geworden" 24,.yes,.unknown,.unknown⟩
private def possessor (time : Tick) (power : Evidence) : Holding := ⟨key,"Samira",time,.yes,power⟩
private def redemption : Redemption := ⟨key,key.issuer,possessor 80 .no,event "IH-4027 bezahlt" 80,.money "EUR",
  .found 50000,.found 30000,.yes,.yes,.unknown⟩
private def handover : Redelivery := ⟨key,possessor 83 .no,key.issuer,event "Original an Werner zurückgegeben" 83,.actual,
  .yes,.yes,.yes,.unknown⟩
private def tender : Redelivery := {handover with deliveredFrom := possessor 83 .yes, kind := .tender}
private def openIssue (g : Guard) : Bool := !(g.established || g.established false)

set_option maxRecDepth 22000
set_option maxHeartbeats 35000000

theorem lawful_possession_alone_does_not_supply_disposal_power_or_a_due_claim :
    ((possessor reviewed .yes).mayClaim bearer issued reviewed).established ∧
    ((possessor reviewed .no).mayClaim bearer issued reviewed).established false ∧
    openIssue ((possessor reviewed .unknown).mayClaim bearer issued reviewed) ∧
    ((possessor 40 .yes).mayClaim bearer issued 40).established false := by decide

theorem a_mechanical_name_signature_suffices_under_the_general_rule_and_the_agreed_additional_form_matters :
    (bearer.printedFormSuffices reviewed).established ∧
    (specialUnmet.signatureRules.specialRequirement key).established ∧
    (specialUnmet.issued reviewed holderClaimSource).established false ∧
    (specialMet.issued reviewed holderClaimSource).established ∧
    openIssue (foreignSpecial.issued reviewed holderClaimSource) ∧
    openIssue ({bearer with signatureRules := .ordinary .no}.issued reviewed holderClaimSource) ∧
    openIssue ({bearer with signatureRules := .unknown}.issued reviewed holderClaimSource) := by decide

theorem theft_and_loss_require_actual_circulation_and_different_documents_neither_prove_nor_disprove_it :
    (stolen.involuntary bearer reviewed).established ∧
    (lost.involuntary bearer reviewed).established ∧
    (involuntaryDirect.involuntary bearer reviewed).established ∧
    ({stolen with actuallyPutIntoCirculation := .no}.binds bearer reviewed).established false ∧
    openIssue ({issued with key.document := "Anderer Schuldtitel"}.involuntary bearer reviewed) := by decide

theorem a_new_personal_condition_between_valid_issuance_and_release_is_not_an_independent_bar :
    (death.noExclusionFromLaterEvent bearer issued reviewed).established ∧
    (incapacity.noExclusionFromLaterEvent bearer issued reviewed).established ∧
    (death.noExclusionFromLaterEvent bearer {issued with route := .unknown} reviewed).established ∧
    openIssue ({issued with route := .unknown}.binds bearer reviewed) ∧
    (death.noExclusionFromLaterEvent specialUnmet issued reviewed).established false ∧
    ({death with act := event "Tod schon vor der Ausstellung" 6}.noExclusionFromLaterEvent bearer issued reviewed).established false := by decide

theorem payment_to_the_actual_bearer_reduces_only_the_outstanding_debt_even_without_disposal_power :
    (redemption.dischargedAmount bearer issued reviewed).2 = some 30000 ∧
    ({redemption with amount := .found 9000}.dischargedAmount bearer issued reviewed).2 = some 9000 ∧
    (redemption.despiteLackOfDisposal bearer issued reviewed).established ∧
    (redemption.dischargedAmount bearer issued 75).2 = none ∧
    ({redemption with payee.possessesOriginal := .no}.dischargedAmount bearer issued reviewed).2 = none ∧
    openIssue ({redemption with applicableOtherBarriersRuledOut := .unknown}.actual bearer issued reviewed) := by decide

theorem the_three_defence_bases_have_distinct_scope_and_no_release_intent_is_insufficient_in_section_794 :
    (Objection.issueValidity bearer.signedAt.name .yes |>.available specialUnmet issued (possessor reviewed .yes) reviewed).established ∧
    (Objection.instrumentTerms key .yes |>.available bearer issued (possessor reviewed .yes) reviewed).established ∧
    (Objection.immediateAgainstHolder key key.issuer "Samira" "Forderung gegen Samira" .yes
      |>.available bearer issued (possessor reviewed .yes) reviewed).established ∧
    (Objection.onlyAbsentVoluntaryRelease .yes |>.available bearer stolen (possessor reviewed .yes) reviewed).established false ∧
    (Objection.onlyAbsentVoluntaryRelease .yes |>.available bearer issued (possessor reviewed .yes) reviewed).established false ∧
    openIssue (Objection.onlyAbsentVoluntaryRelease .yes
      |>.available bearer {issued with route := .unknown} (possessor reviewed .yes) reviewed) ∧
    (Objection.outsideTheseBases .yes |>.available bearer issued (possessor reviewed .yes) reviewed).established false := by decide

theorem tender_preserves_the_counterperformance_distinction_and_ownership_requires_actual_surrender :
    (tender.claimAgainstSurrender bearer issued reviewed).established ∧
    (tender.issuerAcquiresOwnership bearer issued reviewed).established false ∧
    openIssue ({tender with remainsAssignedToThisDemandAtAssessment := .unknown}.claimAgainstSurrender bearer issued reviewed) ∧
    (handover.issuerAcquiresOwnership bearer issued reviewed).established ∧
    (handover.acquiresDespiteLackOfDisposal bearer issued reviewed).established ∧
    (handover.claimAgainstSurrender bearer issued reviewed).established false := by decide

private def prefixId := "bearer-debt-"
private def finding (id source subject phrase : String) (guard : Guard) (time : Option Tick := none) : Branch String :=
  ⟨prefixId ++ id,[source],subject,phrase,guard,time⟩

private def claimCase (id story : String) (b : Instrument := bearer) (c : Circulation := issued)
    (power : Evidence := .yes) (asOf : Tick := reviewed) : PackageCase :=
  ⟨prefixId ++ id,story,[
    finding "bearer-claim" holderClaimSource key.promise "Der verfügungsberechtigte Inhaber kann die nach dem konkreten Versprechen fällige Leistung verlangen."
      ((possessor asOf power).mayClaim b c asOf),
    finding "special-form" signatureConditionSource key.document "Eine in der Urkunde bestimmte besondere Unterzeichnungsform ist im konkreten Fall zu beachten."
      (b.signatureRules.specialRequirement b.key),
    finding "mechanical-signature" printedSignatureSource key.document "Im geprüften gesetzlichen Grundfall genügt die belegte vervielfältigte Namensunterschrift."
      (b.printedFormSuffices asOf),
    finding "involuntary-issue" involuntaryIssueSource key.document "Die konkrete Schuldverschreibung bindet trotz belegter unfreiwilliger Inverkehrgabe."
      (c.involuntary b asOf)
  ],some asOf,[],[]⟩

private def lifeCase (id story : String) (e : IssuerEvent) (c : Circulation := issued) : PackageCase :=
  ⟨prefixId ++ id,story,[
    finding "later-event" laterLifeEventSource key.document
      "Das persönliche Ereignis des Ausstellers nach Ausstellung steht der späteren Ausgabe als eigener Grund nicht entgegen."
      (e.noExclusionFromLaterEvent bearer c reviewed),
    finding "bearer-claim" holderClaimSource key.promise "Der verfügungsberechtigte Inhaber kann die versprochene Leistung verlangen."
      ((possessor reviewed .yes).mayClaim bearer c reviewed)
  ],some reviewed,[],[]⟩

private def redeemCase (id story : String) (p : Redemption := redemption) : PackageCase :=
  let (g,amount) := p.dischargedAmount bearer issued reviewed
  ⟨prefixId ++ id,story,[
    finding "payment" dischargeSource key.promise
      (amount.elim "Belegter Erlöschensumfang durch tatsächliche Leistung an den Inhaber."
        (fun n => s!"Für {n} Cent erlischt das bezeichnete Leistungsversprechen.")) g,
    finding "without-disposal" dischargeSource key.promise
      "Auch die Leistung an den zur Verfügung nicht berechtigten tatsächlichen Inhaber kann den Aussteller befreien."
      (p.despiteLackOfDisposal bearer issued reviewed),
    finding "holder-claim" holderClaimSource key.promise "Der Inhaber ist in diesem Zeitbezug zur Verfügung berechtigt und kann die fällige Leistung verlangen."
      (p.payee.mayClaim bearer issued p.performed.atTime)
  ],some reviewed,[],[]⟩

private def defenceCase (id story : String) (o : Objection) (b : Instrument := bearer) (c : Circulation := issued)
    : PackageCase := ⟨prefixId ++ id,story,[
  finding "objection" defenceSource key.document "Der bezeichnete Einwand kann dem konkreten Inhaber entgegengehalten werden."
    (o.available b c (possessor reviewed .yes) reviewed)
],some reviewed,[],[]⟩

private def surrenderCase (id story : String) (r : Redelivery) : PackageCase := ⟨prefixId ++ id,story,[
  finding "against-surrender" againstSurrenderSource key.promise "Die bezeichnete Leistung ist gegen Aushändigung des Originals geschuldet."
    (r.claimAgainstSurrender bearer issued reviewed),
  finding "issuer-ownership" issuerOwnershipSource key.document "Der Aussteller erwirbt bei der konkreten Aushändigung das Eigentum am Original."
    (r.issuerAcquiresOwnership bearer issued reviewed),
  finding "issuer-ownership-despite-no-power" issuerOwnershipSource key.document
    "Tatsächliche Übergabe bei Einlösung überträgt auch ohne materielle Berechtigung des Inhabers das Eigentum am Original."
    (r.acquiresDespiteLackOfDisposal bearer issued reviewed)
],some reviewed,[],[]⟩

def package : Package := ⟨"bearer-debt-instruments","Inhaberschuldverschreibung nach §§ 793–797 BGB",[
  claimCase "eligible-bearer" "Die Inhaberin besitzt das Original, ist verfügungsberechtigt und das Papier ist fällig.",
  claimCase "ineligible-bearer" "Die Inhaberin besitzt das Original ohne nachgewiesene Verfügungsbefugnis. Die Nichtberechtigung ist ausdrücklich belegt."
    (power := .no),
  claimCase "power-unsettled" "Die Besitzlage ist sicher, die Verfügungsberechtigung noch offen." (power := .unknown),
  claimCase "promise-not-due" "Das Papier ist vor dem rechtlich bestimmten Fälligkeitstag vorgelegt." (asOf := 40),
  claimCase "signature-condition-unmet" "Die Urkunde verlangt eine eigenhändige Unterschrift. Nur ein vervielfältigter Namenszug ist vorhanden." specialUnmet,
  claimCase "signature-condition-met" "Die in der Urkunde vorgesehene eigenhändige Unterschrift ist belegt." specialMet,
  claimCase "special-form-of-another-document" "Eine Formklausel betrifft nachweislich eine andere Urkunde. Die Unterzeichnungsform der geprüften Urkunde bleibt offen." foreignSpecial,
  claimCase "issued-after-theft" "Die gestohlene Originalurkunde wird nachweislich in den Verkehr gebracht." (c := stolen),
  claimCase "issued-after-loss" "Das verlorene Original gelangt nachweislich in den Verkehr." (c := lost),
  claimCase "issued-against-will" "Die Originalurkunde gelangt in demselben Vorgang ohne Ausgabewillen in den Verkehr." (c := involuntaryDirect),
  claimCase "theft-without-circulation" "Die Urkunde wurde gestohlen und nach vollständiger Prüfung noch nicht in Verkehr gebracht."
    (c := {stolen with actuallyPutIntoCirculation := .no}),
  lifeCase "event-after-issuance" "Nach rechtswirksamer Ausstellung stirbt der Aussteller. Der Ausgabevorgang ist nachgewiesen." death,
  lifeCase "personal-event-with-open-will" "Nach dem späteren Eintritt der Geschäftsunfähigkeit wird das Papier ausgegeben. Der Ausgabewille bleibt offen."
    incapacity {issued with route := .unknown},
  lifeCase "event-before-issuance" "Der persönliche Zustand bestand schon vor dem bezeichneten Ausstellungsvorgang."
    {death with act := event "Vorheriger Tod" 6},
  redeemCase "paid-nonowner" "Der Aussteller zahlt 500 Euro an die tatsächliche, aber nicht verfügungsberechtigte Inhaberin. Noch 300 Euro der Schuld waren offen.",
  redeemCase "paid-nonholder" "Der Aussteller hat an eine Person gezahlt, die das Papier nicht innehatte." {redemption with payee.possessesOriginal := .no},
  redeemCase "fractional-payment" "Die tatsächliche Zahlung des Ausstellers beträgt erst 90 Euro." {redemption with amount := .found 9000},
  redeemCase "other-barrier-open" "Die Zahlung ist erfolgt. Eine rechtlich relevante Sperre ist noch nicht geklärt."
    {redemption with applicableOtherBarriersRuledOut := .unknown},
  defenceCase "defect-of-issuance" "Die Einwendung betrifft die tatsächlich nicht gewahrte besondere Ausstellungsform."
    (.issueValidity bearer.signedAt.name .yes) specialUnmet,
  defenceCase "instrument-text-defence" "Eine Einwendung ergibt sich aus dem Text genau dieser Schuldverschreibung."
    (.instrumentTerms key .yes),
  defenceCase "immediate-holder-defence" "Die Einwendung aus einer gesonderten Forderung steht dem Aussteller unmittelbar gegen die tatsächliche Inhaberin zu."
    (.immediateAgainstHolder key key.issuer "Samira" "Forderung gegen Samira" .yes),
  defenceCase "outside-defence" "Die abgegrenzte Einwendung betrifft ausschließlich das Verhältnis des Ausstellers zu einer früheren Person."
    (.outsideTheseBases .yes),
  defenceCase "no-intent-to-release" "Das Original gelangte nach Diebstahl in den Verkehr. Der Aussteller beruft sich nur auf fehlenden Ausgabewillen."
    (.onlyAbsentVoluntaryRelease .yes) bearer stolen,
  surrenderCase "proper-tender" "Die berechtigte Inhaberin bietet das Original für die konkrete Leistung Zug um Zug an." tender,
  surrenderCase "old-tender-with-open-continuation" "Ein Zug-um-Zug-Angebot ist belegt. Ob es für den jetzigen Anspruch fortbesteht, bleibt offen."
    {tender with remainsAssignedToThisDemandAtAssessment := .unknown},
  surrenderCase "actual-return-from-nonowner" "Die nicht verfügungsberechtigte Inhaberin händigt das Original dem Aussteller bei Einlösung tatsächlich aus." handover
]⟩

end GermanLegalLean.BGB.BearerDebtInstrumentCases
