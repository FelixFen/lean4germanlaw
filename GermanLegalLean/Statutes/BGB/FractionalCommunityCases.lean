import GermanLegalLean.Statutes.BGB.FractionalCommunityTransactions

namespace GermanLegalLean.BGB.FractionalCommunityCases

open FractionalCommunity FractionalCommunityManagement FractionalCommunityTransactions
open Obligations (Datum)
open OwnershipProtectionAndCoownership (CoownerTerm ExactUntil FractionalOwnership)
open PerformanceBreach (Occurrence)
open Std.Internal (Rat mkRat)
open SuretyAgreement (fact gap)

def common : CommunityKey := ⟨"Gemeinsames Nutzungsrecht N3", "Gartenanlage Birkenweg"⟩
def club : Community := ⟨common, 30, ["Ida", "Kai", "Liv"], .jointlyHeldRight .yes, .yes⟩
def regime (issue : CommunityIssue) (group : Community := club) : StatutoryReview :=
  ⟨group.key, group.asOf, issue, .no, ""⟩
def event (name : String) (time : Tick) : Occurrence := ⟨name, time, .yes⟩
def portions : ShareReview := ⟨common, 30, .specified
  [⟨"Ida", mkRat 3 5⟩, ⟨"Kai", mkRat 1 5⟩, ⟨"Liv", mkRat 1 5⟩] .yes .yes⟩
def tie : ShareReview := ⟨common, 30, .specified
  [⟨"Ida", mkRat 1 2⟩, ⟨"Kai", mkRat 1 4⟩, ⟨"Liv", mkRat 1 4⟩] .yes .yes⟩
def inDoubt : ShareReview := {portions with determination := .equalInDoubt .yes}

def harvest : CommonFruit := ⟨common, .found 20000, "EUR-Cent", event "Erlangter Anteil am Fruchterlös" 32,
  36, .found 30, .yes⟩
def use : ContemporaneousUse := ⟨common, "Ida", "Ein Beet im Mitgebrauch pflegen", 30, .no⟩
def repair : ManagementMeasure := ⟨common, "Sicherung des lockeren Zauns", 30, "Ida", "Erhalt der Umfriedung"⟩
def preserve : Preservation := ⟨repair, .yes, .pending 30 .yes⟩
def administration : AdministrationReview := ⟨repair, .yes, .no, [], .yes⟩
def vote (name : String) (choice : Evidence) : Ballot :=
  ⟨common, repair.question, name, event ("Stimmabgabe " ++ name) 29, .yes, choice⟩
def decision : MajorityReview := ⟨administration, [vote "Ida" .yes, vote "Kai" .no, vote "Liv" .no], .yes⟩
def affectingKai : BenefitImpairment := ⟨common, repair.question, "Kai", 30, .yes, .no⟩
def request : EquitableRequest := ⟨administration, .no, .no, .yes⟩

def following : Community := {club with asOf := 41, members := ["Mina", "Kai", "Liv"]}
def succession : ManagementSuccession := {
  previous := club
  following := following
  predecessor := "Ida"
  successor := "Mina"
  retainedShare := "Anteil N3-A"
  transfer := event "Erwerb von N3-A durch Mina" 40
  kind := .particular
  transfersThisShare := .yes
  arrangement := event "Beschluss zur Verwaltung des Nutzungsrechts" 32
  arrangementCommunity := common
  establishesManagementOrUse := .yes
  legallyMadeByTheParticipants := .yes
  validDuring := .unlimited
  estateConnection := .separateRight .yes
}

def parcel := "Grundstück Birkenweg 4"
def landKey : CommunityKey := ⟨"Bruchteilseigentum Birkenweg 4", parcel⟩
def oldOwners : FractionalOwnership := ⟨⟨parcel, .land⟩,
  [⟨succession.retainedShare, "Ida", .yes⟩, ⟨"Anteil N3-B", "Kai", .yes⟩, ⟨"Anteil N3-C", "Liv", .yes⟩],
  30, .yes, .yes⟩
def newOwners : FractionalOwnership := {oldOwners with asOf := 41, owners :=
  [⟨succession.retainedShare, "Mina", .yes⟩, ⟨"Anteil N3-B", "Kai", .yes⟩, ⟨"Anteil N3-C", "Liv", .yes⟩]}
def landTerms : CoownerTerm := {
  succession := ⟨oldOwners, 41, parcel, succession.retainedShare, "Ida", "Mina", succession.transfer, .particular, .yes⟩
  occurrence := succession.arrangement
  property := parcel
  share := succession.retainedShare
  kind := .administrationOrUse
  adoptedByRelevantOwners := .yes
  otherwiseOperativeAgainstPredecessor := .yes
  validDuring := .unlimited
  registry := ⟨some ⟨event "Eintragung der Benutzungsregel" 33, parcel, succession.retainedShare,
    .shareBurden succession.arrangement.name, .yes⟩, .yes⟩
}
def landCase : ManagementSuccession := {succession with
  previous := {club with key := landKey, title := .coownership oldOwners}
  following := {following with key := landKey, title := .coownership newOwners}
  arrangementCommunity := landKey
  estateConnection := .coownedLand landTerms}

def testLand (file : ManagementSuccession) (effect : EffectDirection) : Guard :=
  file.effect (regime .succession file.previous) (regime .succession file.following) effect

def part : ShareDisposition := ⟨common, 30, "Ida", "Verfügung über N3-A", "Anteil N3-A", .yes⟩
def jointDisposition : WholeDisposition := ⟨common, "Verfügung über N3 im Ganzen", 30,
  club.members.map fun person => ⟨common, "Verfügung über N3 im Ganzen", person, 30, .yes⟩⟩
def charge : CommunityCharge := ⟨common, "Gemeinsame Zaunreparatur Z14", 35, event "Reparaturaufwand Z14" 30,
  .found 30, .preservation, .yes, .yes, .found 18000, "EUR-Cent"⟩

def openIssue (guard : Guard) : Bool := !guard.established && !guard.established false

set_option maxRecDepth 22000
set_option maxHeartbeats 80000000

theorem the_fractional_default_and_the_equal_shares_rule_require_different_premises :
    ((regime .shareSize).fractionalRegime club .shareSize).established ∧
    (inDoubt.apportioned club (regime .shareSize) "Kai").value? = some (mkRat 1 3) ∧
    (portions.apportioned club (regime .shareSize) "Kai").value? = some (mkRat 1 5) ∧
    ({inDoubt with determination := .unknown}.apportioned club (regime .shareSize) "Kai").value? = none ∧
    ({regime .shareSize with substitutingStatutoryRuleApplies := .yes, legalProvision := "Anderer gesetzlicher Teilungsmaßstab"}.fractionalRegime club .shareSize).established false := by decide +kernel

theorem historic_fruit_is_allocated_by_historic_portions_allowing_compatible_use_separately :
    (harvest.amount club (regime .fruits) (regime .shareSize) portions "Ida").value? = some (mkRat 12000 1) ∧
    (harvest.amount following (regime .fruits following) (regime .shareSize following) portions "Mina").value? = none ∧
    (use.permitted club (regime .personalUse)).established ∧
    ({use with interferesWithOtherParticipantsUse := .yes}.permitted club (regime .personalUse)).established false ∧
    openIssue ({use with interferesWithOtherParticipantsUse := .unknown}.permitted club (regime .personalUse)) := by decide +kernel

theorem prior_consent_differs_from_the_residual_power_to_preserve :
    (collectiveManagement club (regime .management)).established ∧
    (preserve.individualAuthority club (regime .management)).established ∧
    (preserve.priorConsentClaim club (regime .management)).established ∧
    ({preserve with execution := .carriedOut (event "Reparatur ausgeführt" 29)}.priorConsentClaim club (regime .management)).established false ∧
    ({preserve with necessaryForKeepingTheCommonObject := .no}.individualAuthority club (regime .management)).established false := by decide +kernel

theorem a_sixty_percent_share_outvotes_two_fifth_shares_even_without_other_votes :
    (decision.authorizedDecision club (regime .management) (regime .shareSize) portions).established ∧
    ({decision with ballots := [vote "Ida" .yes], allOperativeBallotsRecorded := .unknown}.shareMajority club portions (regime .shareSize)).established ∧
    (decision.shareMajority club tie (regime .shareSize)).established false ∧
    openIssue ({decision with ballots := [vote "Ida" .yes], allOperativeBallotsRecorded := .unknown}.shareMajority club tie (regime .shareSize)) := by decide +kernel

theorem majority_and_equitable_request_are_both_subject_to_the_individual_protection :
    (request.claim club (regime .management)).established ∧
    ({request with existingAgreementGovernsThisQuestion := .yes}.claim club (regime .management)).established false ∧
    openIssue ({request with existingMajorityDecisionGovernsThisQuestion := .unknown}.claim club (regime .management)) ∧
    ({decision with administration := {administration with substantiallyChangesTheObject := .yes}}.authorizedDecision club (regime .management) (regime .shareSize) portions).established false ∧
    ({decision with administration := {administration with impairments := [affectingKai]}}.authorizedDecision club (regime .management) (regime .shareSize) portions).established false ∧
    ({request with administration := {administration with impairments := [affectingKai]}}.claim club (regime .management)).established false ∧
    ({request with administration := {administration with impairments := [{affectingKai with
        individuallyConsentedToThisImpairment := .yes}]}}.claim club (regime .management)).established := by decide +kernel

theorem fixed_management_terms_follow_only_the_relevant_particular_succession :
    (succession.effect (regime .succession) (regime .succession following) .forSuccessor).established ∧
    (succession.effect (regime .succession) (regime .succession following) .againstSuccessor).established ∧
    ({succession with kind := .universal}.effect (regime .succession) (regime .succession following)
      .againstSuccessor).established false ∧
    ({succession with validDuring := .through 39}.effect (regime .succession) (regime .succession following)
      .againstSuccessor).established false ∧
    openIssue ({succession with estateConnection := .unknown}.effect (regime .succession)
      (regime .succession following) .againstSuccessor) := by decide +kernel

theorem land_registry_obligation_matches_the_kind_of_the_specific_term :
    (testLand landCase .againstSuccessor).established ∧
    (testLand {landCase with estateConnection := .coownedLand {landTerms with registry := ⟨none,.yes⟩}}
      .againstSuccessor).established false ∧
    (testLand {landCase with estateConnection := .coownedLand {landTerms with kind := .exclusionPermanently}}
      .againstSuccessor).established false ∧
    (testLand {landCase with estateConnection := .coownedLand {landTerms with registry := ⟨none,.yes⟩}}
      .forSuccessor).established ∧
    (testLand {landCase with estateConnection := .unknown} .forSuccessor).established ∧
    openIssue (testLand {landCase with estateConnection := .coownedLand {landTerms with registry := {}}}
      .againstSuccessor) := by decide +kernel

theorem the_same_registered_share_must_have_transferred_even_for_a_favourable_effect :
    (testLand landCase .forSuccessor).established ∧
    (testLand {landCase with retainedShare := "Anteil N3-B", estateConnection := .unknown} .forSuccessor).established false ∧
    (testLand {landCase with retainedShare := "Anteil N3-B"} .againstSuccessor).established false := by decide +kernel

theorem a_whole_disposition_requires_each_member_but_a_fractional_disposition_does_not :
    (part.authority club (regime .disposal)).established ∧
    ({part with belongsToProposer := .no}.authority club (regime .disposal)).established false ∧
    (jointDisposition.authority club (regime .disposal)).established ∧
    ({jointDisposition with participants := [⟨common,jointDisposition.disposition,"Kai",30,.no⟩]}.authority club (regime .disposal)).established false ∧
    openIssue ({jointDisposition with participants := jointDisposition.participants.take 2}.authority club (regime .disposal)) := by decide +kernel

theorem eligible_costs_are_shared_in_exact_proportion_but_personal_costs_are_excluded :
    (charge.contribution club (regime .expenses) (regime .shareSize) portions "Ida").value? = some (mkRat 10800 1) ∧
    (charge.contribution club (regime .expenses) (regime .shareSize) portions "Kai").value? = some (mkRat 3600 1) ∧
    ({charge with kind := .solelyPersonal}.participantObligation club (regime .expenses) "Ida").established false ∧
    ({charge with total := .unknown}.participantObligation club (regime .expenses) "Ida").established ∧
    ({charge with total := .unknown}.contribution club (regime .expenses) (regime .shareSize) portions "Ida").value? = none := by decide +kernel

theorem each_statutory_cost_kind_has_a_realisable_contribution :
    ([CostKind.burdenOfObject, .preservation, .administration, .commonUse].all fun kind =>
      ({charge with kind := kind}.contribution club (regime .expenses) (regime .shareSize) portions "Kai").value? ==
        some (mkRat 3600 1)) := by decide +kernel

private def branch (id text : String) (sources : List String) (guard : Guard) : Branch String :=
  ⟨id, sources, common.subject, text, guard, none⟩

private def case (id description : String) (asOf : Tick) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  ⟨id, description, findings, some asOf, [], issues⟩

private def amountEquals (source text : String) (amount : Datum Rat) (expected : Rat) : Guard :=
  match amount with
  | .found value => .check (text ++ s!" ({value})") (value == expected)
  | .unknown => gap source text
  | .disputed => fact source text .disputed

def cases : List PackageCase := [
  case "741-GEMEINSAMES-RECHT" "Drei Personen halten das bezeichnete Recht gemeinsam. Für eine Variante ist eine vorrangige gesetzliche Zuweisung festgestellt." 30 [
    branch "bruchteil-regime" "Die Regeln über die Gemeinschaft nach Bruchteilen greifen für die geprüfte Frage." [applicationSource]
      ((regime .shareSize).fractionalRegime club .shareSize),
    branch "spezialzuweisung" "Das Bruchteilsrecht greift trotz des festgestellten vorrangigen Gesetzes ein." [applicationSource]
      ({regime .shareSize with substitutingStatutoryRuleApplies := .yes, legalProvision := "Gesetzliche Sonderregel im Beispiel"}.fractionalRegime club .shareSize),
    branch "spezialfrage-offen" "Die Bruchteilsregel greift trotz ungeprüfter Sonderregelungsfrage ein." [applicationSource]
      ({regime .shareSize with substitutingStatutoryRuleApplies := .unknown}.fractionalRegime club .shareSize)],
  case "742-ANTEILE" "Im Zweifelsfall sind drei Berechtigte mit gleichem Anteil anzusetzen. Eine wirksam nachgewiesene Verteilung 3/5, 1/5, 1/5 ergibt eine andere Quote." 30 [
    branch "ein-drittel" "Kai hat im Fall der Zweifelsregel den Anteil 1/3." [equalSource]
      (amountEquals equalSource "Anteil von Kai" (inDoubt.apportioned club (regime .shareSize) "Kai") (mkRat 1 3)),
    branch "einer-von-fuenf" "Die ausdrückliche Quotenregel gibt Kai den Anteil 1/5." [equalSource]
      (amountEquals equalSource "Festgestellter Anteil von Kai" (portions.apportioned club (regime .shareSize) "Kai") (mkRat 1 5)),
    branch "keine-gleichheit" "Trotz ausdrücklicher und wirksamer Quoten gilt die Zweifelsregel." [equalSource]
      (portions.equality club (regime .shareSize)),
    branch "unbekannt-ist-offen" "Bei ungeprüfter Aufteilung ergibt sich für Kai ein Drittel." [equalSource]
      (amountEquals equalSource "Maßgebliche Anteilsregel für Kai" ({portions with determination := .unknown}.apportioned club (regime .shareSize) "Kai") (mkRat 1 3))],
  case "743-FRUECHTE-UND-MITGEBRAUCH" "Der Erlös aus der gemeinschaftlichen Sache beträgt 200 Euro. Maßgeblich sind die Anteilsrechte bei Zeitmarke 30. Der Eingang erfolgt bei 32. Bei 41 ist ein Anteil bereits auf Mina übergegangen." 41 [
    branch "fruchtanteil-120" "Ida stehen anteilig 120 Euro Fruchterlös zu." [fruitsSource,equalSource]
      (amountEquals fruitsSource "Fruchterlös von Ida in Cent" (harvest.amount club (regime .fruits) (regime .shareSize) portions "Ida") (mkRat 12000 1)),
    branch "fremde-zeit" "Minas spätere Beteiligung begründet im Beispiel das Fruchtrecht aus der älteren Zuteilung." [fruitsSource]
      (harvest.entitled following (regime .fruits following) "Mina"),
    branch "mitgebrauch" "Ida darf das Beet so nutzen, dass der Mitgebrauch der anderen unberührt bleibt." [compatibleUseSource]
      (use.permitted club (regime .personalUse)),
    branch "einseitige-sperre" "Ida darf trotz der festgestellten Beeinträchtigung des Mitgebrauchs diese Einzelnutzung vornehmen." [compatibleUseSource]
      ({use with interferesWithOtherParticipantsUse := .yes}.permitted club (regime .personalUse))],
  case "744-ERHALTUNG" "Der lose Zaun muss für den Erhalt des gemeinsamen Objekts gesichert werden. Vor der Reparatur bei noch offenem Ablaufdatum und nach der Reparatur liegen unterschiedliche Belege vor." 30 [
    branch "gemeinsame-verwaltung" "Die Verwaltungsbefugnis steht den Teilhabern gemeinsam zu." [collectiveSource]
      (collectiveManagement club (regime .management)),
    branch "notwendige-einzelmassnahme" "Ida kann die notwendige Erhaltungsmaßnahme einzeln treffen." [preservationSource]
      (preserve.individualAuthority club (regime .management)),
    branch "keine-erhaltung" "Ida kann nach der Erhaltungsregel auch eine konkret entbehrliche Maßnahme einzeln treffen." [preservationSource]
      ({preserve with necessaryForKeepingTheCommonObject := .no}.individualAuthority club (regime .management)),
    branch "vorab-einwilligung" "Die vorherige Einwilligung kann für die noch bevorstehende Sicherung verlangt werden." [priorConsentSource]
      (preserve.priorConsentClaim club (regime .management)),
    branch "reparatur-schon-ausgefuehrt" "Eine vorherige Einwilligung kann auch für die bereits erfolgte Sicherung verlangt werden." [priorConsentSource]
      ({preserve with execution := .carriedOut (event "Reparatur ausgeführt" 29)}.priorConsentClaim club (regime .management))],
  case "745-MEHRHEIT-NACH-ANTEILEN" "Ida stimmt zu. Kai und Liv stimmen dagegen. Idas Quote beträgt im Ausgangsfall 3/5 und im Vergleichsfall genau 1/2." 30 [
    branch "ordnungsgemaesser-beschluss" "Idas Stimme trägt den ordnungsgemäßen Beschluss unter den weiteren gesetzlichen Voraussetzungen." [voteSource,weightSource]
      (decision.authorizedDecision club (regime .management) (regime .shareSize) portions),
    branch "mehrheit-trotz-zwei-gegenstimmen" "Die Zustimmung von drei Fünfteln übersteigt die Hälfte der Anteile." [weightSource]
      (decision.shareMajority club portions (regime .shareSize)),
    branch "genau-halbe-stimmen" "Die Stimme mit exakt 1/2 erreicht die Stimmenmehrheit." [voteSource,weightSource]
      (decision.shareMajority club tie (regime .shareSize)),
    branch "gegensinniger-stimmbeleg" "Eine ebenfalls bestätigte gegensinnige Akte zur Gültigkeit von Idas Stimme reicht für eine Mehrheit." [weightSource]
      ({decision with ballots := decision.ballots ++ [{vote "Ida" .yes with isOperativeBallot := .no}]}.shareMajority club portions (regime .shareSize))],
  case "745-BILLIGKEIT-UND-GRENZEN" "Für dieselbe Maßnahme werden vorhandene Vereinbarungen, eine wesentliche Veränderung oder eine Beeinträchtigung von Kais Nutzungsanteil getrennt festgestellt." 30 [
    branch "billigkeitsanspruch" "Ida kann die konkret beurteilte billige Regelung verlangen, wenn bislang keine einschlägige Regelung gilt." [equitableSource]
      (request.claim club (regime .management)),
    branch "vorhandene-regelung" "Ida kann nach der Auffangregel eine andere Regelung trotz wirksamer bestehender Vereinbarung verlangen." [equitableSource]
      ({request with existingAgreementGovernsThisQuestion := .yes}.claim club (regime .management)),
    branch "wesentliche-aenderung" "Die wesentliche Änderung kann durch den Mehrheitsbeschluss bewirkt werden." [voteSource,substantialSource]
      ({decision with administration := {administration with substantiallyChangesTheObject := .yes}}.authorizedDecision club (regime .management) (regime .shareSize) portions),
    branch "wesentlichkeitsgrenze" "Die beurteilte Maßnahme ist eine wesentliche Veränderung des Gegenstands." [substantialSource]
      ({administration with substantiallyChangesTheObject := .yes}.essentialChange club (regime .management)),
    branch "eigenes-nutzungsrecht" "Die beantragte Regelung beeinträchtigt Kais quotenbezogene Nutzung ohne seine Zustimmung." [enjoymentSource]
      ({administration with impairments := [affectingKai]}.unauthorizedImpairment club),
    branch "einwilligung-fehlt" "Ida kann diese Regelung trotz Verletzung von Kais Nutzungsanteil ohne seine Zustimmung verlangen."
      [equitableSource,enjoymentSource]
      ({request with administration := {administration with impairments := [affectingKai]}}.claim club (regime .management)),
    branch "betroffener-stimmt-zu" "Bei Kais konkreter Zustimmung greift die individuelle Nutzungsschranke hier nicht." [equitableSource,enjoymentSource]
      ({request with administration := {administration with impairments := [{affectingKai with
        individuallyConsentedToThisImpairment := .yes}]}}.claim club (regime .management))],
  case "746-SONDERNACHFOLGE" "Ida überträgt den bestimmten Anteil an Mina. Die Regelung der Nutzung wurde vorher wirksam getroffen. Im Vergleich liegt Gesamtrechtsnachfolge vor oder die Regelung ist ausgelaufen." 41 [
    branch "zugunsten" "Die konkrete Regelung wirkt bei der Sondernachfolge zugunsten von Mina." [bindingSource]
      (succession.effect (regime .succession) (regime .succession following) .forSuccessor),
    branch "zulasten" "Die konkrete Regelung wirkt bei der Sondernachfolge gegen Mina." [bindingSource]
      (succession.effect (regime .succession) (regime .succession following) .againstSuccessor),
    branch "universalsukzession" "Die Sondernachfolgeregel trägt die Wirkung auch für diese Gesamtrechtsnachfolge." [bindingSource]
      ({succession with kind := .universal}.effect (regime .succession) (regime .succession following) .againstSuccessor),
    branch "ausgelaufener-beschluss" "Eine bereits beendete Nutzungsregel bindet nach dem Anteilsübergang weiter." [bindingSource]
      ({succession with validDuring := .through 39}.effect (regime .succession) (regime .succession following) .againstSuccessor)],
  case "746-GRUNDBUCHBINDUNG" "Mina übernimmt einen Miteigentumsanteil an einem Grundstück. Für die Wirkung gegen Mina prüfen wir die Eintragung, ein leeres Grundbuchdossier und die Eintragung einer anderen Klausel." 41 [
    branch "genau-eingetragen" "Die vor dem Übergang eingetragene Nutzungsregel bindet Mina in der geprüften Richtung." [bindingSource,landSource]
      (testLand landCase .againstSuccessor),
    branch "sicher-keine-eintragung" "Die belegt fehlende Eintragung reicht für die Wirkung gegen Mina aus." [bindingSource,landSource]
      (testLand {landCase with estateConnection := .coownedLand {landTerms with registry := ⟨none,.yes⟩}} .againstSuccessor),
    branch "grundbuch-offen" "Die Wirkung gegen Mina ist bei ungeklärter Eintragung festgestellt." [bindingSource,landSource]
      (testLand {landCase with estateConnection := .coownedLand {landTerms with registry := {}}} .againstSuccessor),
    branch "andere-klausel" "Die Eintragung eines Aufhebungsausschlusses reicht für die Wirkung der separaten Benutzungsregel aus." [bindingSource,landSource]
      (testLand {landCase with estateConnection := .coownedLand {landTerms with kind := .exclusionPermanently}} .againstSuccessor),
    branch "fremder-anteil-bei-guenstiger-wirkung" "Auch bei Angabe von Kais Anteil wirkt die Regelung im geprüften Übergang zugunsten von Mina." [bindingSource,landSource]
      (testLand {landCase with retainedShare := "Anteil N3-B", estateConnection := .unknown} .forSuccessor)],
  case "747-ANTEIL-UND-GESAMTGEGENSTAND" "Ida verfügt erst über ihren Anteil. Im zweiten Fall verfügen alle über das ganze Recht. Für Varianten fehlt Kais Mitwirkung ausdrücklich oder Livs Mitwirkung ist unbekannt." 30 [
    branch "eigener-anteil" "Ida ist für die Verfügung über ihren eigenen Anteil befugt." [individualSource]
      (part.authority club (regime .disposal)),
    branch "fremder-anteil" "Idas Anteilsbefugnis erfasst auch einen fremden Anteil." [individualSource]
      ({part with belongsToProposer := .no}.authority club (regime .disposal)),
    branch "alle-wirken-mit" "Alle rechtlich Beteiligten wirken an der Verfügung über den Gesamtgegenstand mit." [wholeSource]
      (jointDisposition.authority club (regime .disposal)),
    branch "verweigerte-mitwirkung" "Die Gesamtverfügung kann auf die gemeinschaftliche Befugnis gestützt werden, obwohl Kai erwiesenermaßen nicht beteiligt ist." [wholeSource]
      ({jointDisposition with participants := [⟨common,jointDisposition.disposition,"Kai",30,.no⟩]}.authority club (regime .disposal)),
    branch "mitwirkung-offen" "Die gemeinschaftliche Verfügungsbefugnis ist bei ungeklärter Beteiligung von Liv belegt." [wholeSource]
      ({jointDisposition with participants := jointDisposition.participants.take 2}.authority club (regime .disposal))],
  case "748-ERHALTUNGSAUFWAND" "Die gemeinsam zu tragende Zaunreparatur kostet 180 Euro. Ida hält 3/5, Kai 1/5. Ein Vergleich betrifft ausschließlich private Aufwendungen." 35 [
    branch "grundpflicht" "Ida trägt den gemeinschaftlichen Erhaltungsaufwand im Innenverhältnis entsprechend ihrer Quote." [costsSource]
      (charge.participantObligation club (regime .expenses) "Ida"),
    branch "anteil-ida" "Idas Beitrag für die Erhaltung beträgt 108 Euro." [costsSource,equalSource]
      (amountEquals costsSource "Kostenanteil Ida in Cent"
        (charge.contribution club (regime .expenses) (regime .shareSize) portions "Ida") (mkRat 10800 1)),
    branch "anteil-kai" "Kais Beitrag für die Erhaltung beträgt 36 Euro." [costsSource,equalSource]
      (amountEquals costsSource "Kostenanteil Kai in Cent"
        (charge.contribution club (regime .expenses) (regime .shareSize) portions "Kai") (mkRat 3600 1)),
    branch "persoenliche-ausgaben" "Rein private Aufwendungen sind Kosten der Gemeinschaft nach § 748." [costsSource]
      ({charge with kind := .solelyPersonal}.participantObligation club (regime .expenses) "Kai"),
    branch "kostenhoehe-offen" "Bei unbezifferten Gesamtkosten beträgt Idas Beitrag 108 Euro." [costsSource,equalSource]
      (amountEquals costsSource "Kostenanteil Ida bei offener Ausgabehöhe"
        ({charge with total := .unknown}.contribution club (regime .expenses) (regime .shareSize) portions "Ida") (mkRat 10800 1))],
  case "748-KOSTENARTEN" "Die getrennten Ausgaben betragen jeweils 180 Euro. Die Fälle betreffen eine Last der Sache, Verwaltungskosten und Kosten der gemeinschaftlichen Benutzung." 35 (
    [("last", "Lasten der gemeinsamen Sache", CostKind.burdenOfObject),
     ("verwaltung", "Verwaltungskosten", CostKind.administration),
     ("nutzung", "Kosten der gemeinschaftlichen Nutzung", CostKind.commonUse)].map fun (id, label, kind) =>
      branch id (label ++ " begründen für Kai einen anteiligen Beitrag von 36 Euro.") [costsSource,equalSource]
        (amountEquals costsSource (label ++ " und Quote von Kai")
          ({charge with kind := kind}.contribution club (regime .expenses) (regime .shareSize) portions "Kai") (mkRat 3600 1)))
]

def package : Package := ⟨"fractional-community", "Gemeinschaft nach Bruchteilen und ihre Verwaltung", cases⟩

end GermanLegalLean.BGB.FractionalCommunityCases
