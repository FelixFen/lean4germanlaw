import GermanLegalLean.Statutes.BGB.FractionalPartitionDemand
import GermanLegalLean.Statutes.BGB.FractionalCommunityCases

namespace GermanLegalLean.BGB.FractionalPartitionDemandCases

open FractionalCommunity FractionalPartitionDemand FractionalCommunityCases

def demand : MemberDemand := ⟨common,30,"Ida","Konkreter wichtiger Grund für die sofortige Aufhebung",.yes⟩
def ordinaryDemand : MemberDemand := {demand with reason := "", importantReasonForDemandAtThisTime := .no}
def permanent : PartitionTerm := ⟨common,"Ausschluss Nr. 41",event "Beschlossene Vereinbarung am Tisch" 15,
  .unlimitedExclusion,.yes,.yes,.no⟩
def temporary : PartitionTerm := {permanent with kind := .fixedExclusion (.found 60)}
def unlawful : PartitionTerm := {permanent with purportsToOverrideTheClaimDespiteImportantReason := .yes}
def notice : RequiredNotice := ⟨.found (some (event "Zugang der Kündigung zu dieser Vereinbarung" 25)),.yes,.found 35,.yes,.unknown⟩
def withNotice : PartitionTerm := {permanent with kind := .noticePeriod notice}
def noticeBeforeTerm : PartitionTerm := {permanent with kind := .noticePeriod {notice with
  received := .found (some (event "Früherer Zugang vor der Vereinbarung" 12))}}
def noticeFile (term : PartitionTerm) : PartitionRecords := ⟨[term],[],.yes,.yes⟩
def noTerms : PartitionRecords := ⟨[],[],.yes,.yes⟩
def at35 : Community := {club with asOf := 35}
def death : ParticipantDeath := ⟨common,temporary.id,"Liv",event "Tod der Teilhaberin Liv" 28,.yes,.unknown,.residualDoubt .yes⟩
def deathFile : PartitionRecords := {noticeFile temporary with deaths := [death]}
def afterDeath : Community := {club with members := ["Ida","Kai","Livs Erbin"]}
def ordinaryDissolution := regime .dissolution
def sinceTransfer : PartitionSuccessor := {
  previous := club
  subsequent := following
  term := permanent
  formerParticipant := "Ida"
  newParticipant := "Mina"
  shareId := succession.retainedShare
  transfer := succession.transfer
  transferKind := .particular
  thisShareTransferred := .yes
  deaths := []
  allRelevantDeathsReviewed := .yes
  classification := .outsideLandCoownership .yes
}
def landTermsForPartition := {landTerms with
  occurrence := event permanent.id permanent.agreed.atTime,
  kind := .exclusionPermanently,
  registry := ⟨some ⟨event "Eintragung des Ausschlusses" 33, parcel, succession.retainedShare,
    .shareBurden permanent.id,.yes⟩,.yes⟩}
def landTransfer : PartitionSuccessor := {sinceTransfer with
  previous := landCase.previous
  subsequent := landCase.following
  term := {permanent with key := landKey}
  classification := .landCoownership landTermsForPartition}
def title : AttachingCreditor := ⟨common,30,"Genau diese Gläubigerin","Ida",succession.retainedShare,
  "Vollstreckungstitel K19",event "Zugriff auf den bezeichneten Anteil" 28,{club with asOf := 28},
  .yes,.yes,.enforceableBeyondProvisional .yes⟩
def earlierLand : Community := {landCase.previous with asOf := 28, title := .coownership {oldOwners with asOf := 28}}
def landTitle : AttachingCreditor := {title with
  key := landKey
  reviewedAt := landCase.following.asOf
  communityAtAttachment := earlierLand}

set_option maxRecDepth 23000
set_option maxHeartbeats 80000000

theorem statutory_partition_right_and_unlawful_restriction_have_separate_requirements :
    (ordinaryDemand.mayDemand club ordinaryDissolution noTerms).established ∧
    (ordinaryDemand.mayDemand club ordinaryDissolution (noticeFile permanent)).established false ∧
    (unlawful.impermissible club).established ∧
    (permanent.impermissible club).established false ∧
    (ordinaryDemand.mayDemand club ordinaryDissolution (noticeFile unlawful)).established ∧
    openIssue (ordinaryDemand.mayDemand club ordinaryDissolution {noTerms with allRelevantTermsReviewed := .unknown}) := by decide +kernel

theorem important_reason_overrides_each_of_two_distinct_contractual_barriers :
    (demand.overrides club ordinaryDissolution (noticeFile permanent) .exclusion).established ∧
    (demand.overrides club ordinaryDissolution (noticeFile withNotice) .noticePeriod).established ∧
    (ordinaryDemand.overrides club ordinaryDissolution (noticeFile permanent) .exclusion).established false ∧
    (ordinaryDemand.mayDemand club ordinaryDissolution (noticeFile withNotice)).established false ∧
    ({ordinaryDemand with atTime := 35}.mayDemand at35 (regime .dissolution at35) (noticeFile withNotice)).established ∧
    ({ordinaryDemand with atTime := 35}.mayDemand at35 (regime .dissolution at35) (noticeFile noticeBeforeTerm)).established false := by decide +kernel

theorem death_changes_a_fixed_restriction_under_the_doubt_rule :
    (death.endsByStatutoryDoubt temporary afterDeath).established ∧
    (death.endsByStatutoryDoubt permanent afterDeath).established false ∧
    (ordinaryDemand.mayDemand afterDeath ordinaryDissolution deathFile).established ∧
    ({death with interpretation := .persistsThroughDeath .yes}.endsFixedTerm temporary afterDeath).established false ∧
    openIssue (ordinaryDemand.mayDemand afterDeath ordinaryDissolution {deathFile with deaths :=
      [{death with wasParticipantAtDeath := .unknown}]}) := by decide +kernel

theorem successor_effect_uses_relevant_registration_only_against_the_successor :
    (sinceTransfer.effect ordinaryDissolution (regime .dissolution following) .forSuccessor).established ∧
    (sinceTransfer.effect ordinaryDissolution (regime .dissolution following) .againstSuccessor).established ∧
    ({sinceTransfer with transferKind := .universal}.effect ordinaryDissolution
      (regime .dissolution following) .againstSuccessor).established false ∧
    (landTransfer.effect (regime .dissolution landCase.previous) (regime .dissolution landCase.following)
      .againstSuccessor).established ∧
    ({landTransfer with classification := .landCoownership {landTermsForPartition with registry := ⟨none,.yes⟩}}.effect
      (regime .dissolution landCase.previous) (regime .dissolution landCase.following) .againstSuccessor).established false ∧
    ({landTransfer with classification := .unknown}.effect (regime .dissolution landCase.previous)
      (regime .dissolution landCase.following) .forSuccessor).established := by decide +kernel

theorem attachment_with_the_same_title_allows_the_creditor_to_demand_partition :
    (title.mayDemand club ordinaryDissolution).established ∧
    ({title with title := .provisionallyEnforceable .yes}.mayDemand club ordinaryDissolution).established false ∧
    openIssue ({title with title := .provisionallyEnforceable .no}.mayDemand club ordinaryDissolution) ∧
    openIssue ({title with title := .notEnforceable .no}.mayDemand club ordinaryDissolution) ∧
    ({title with exactFractionAttachedByCreditorUnderThisTitle := .no}.mayDemand club ordinaryDissolution).established false ∧
    openIssue ({title with title := .unknown}.mayDemand club ordinaryDissolution) := by decide +kernel

theorem a_persisting_attachment_uses_its_historical_owner_and_the_exact_fraction :
    (landTitle.mayDemand landCase.following (regime .dissolution landCase.following)).established ∧
    ({landTitle with shareId := "Anteil N3-B"}.mayDemand landCase.following (regime .dissolution landCase.following)).established false ∧
    ({landTransfer with shareId := "Anteil N3-B"}.effect (regime .dissolution landCase.previous)
      (regime .dissolution landCase.following) .forSuccessor).established false := by decide +kernel

theorem contrary_reports_on_the_same_clause_or_death_are_distinguished_from_independent_barriers :
    openIssue (ordinaryDemand.mayDemand club ordinaryDissolution {noTerms with terms := [permanent,unlawful]}) ∧
    openIssue (ordinaryDemand.mayDemand afterDeath ordinaryDissolution {deathFile with deaths :=
      [death,{death with interpretation := .persistsThroughDeath .yes}]}) ∧
    (ordinaryDemand.mayDemand club ordinaryDissolution {noTerms with terms :=
      [permanent,unlawful,{permanent with id := "Andere wirksame Klausel"}]}).established false := by decide +kernel

private def result (id description : String) (sources : List String) (guard : Guard) : Branch String :=
  ⟨id,sources,common.subject,description,guard,none⟩

private def checkCase (id description : String) (asOf : Tick) (findings : List (Branch String)) : PackageCase :=
  ⟨id,description,findings,some asOf,[],[]⟩

def cases : List PackageCase := [
  checkCase "749-REGEL-UND-DAUERHAFTE-SPERRE" "Ida will die Gemeinschaft aufheben. Im Ausgangsfall sind keine entgegenstehenden Vereinbarungen festgestellt. Im Vergleich besteht eine wirksame unbefristete Sperre." 30 [
    result "grundanspruch" "Ida kann als Teilhaberin die Aufhebung verlangen." [demandSource]
      (ordinaryDemand.mayDemand club ordinaryDissolution noTerms),
    result "wirksame-sperre" "Ida ist trotz wirksamer Sperre und fehlenden wichtigen Grundes zur Aufhebung berechtigt." [demandSource]
      (ordinaryDemand.mayDemand club ordinaryDissolution (noticeFile permanent)),
    result "unbekannte-sperre" "Trotz ungeprüfter anderweitiger wirksamer Abreden ist der Anspruch schon belegt." [demandSource]
      (ordinaryDemand.mayDemand club ordinaryDissolution {noTerms with allRelevantTermsReviewed := .unknown}),
    result "wichtiger-grund" "Der konkret am Stichtag belegte wichtige Grund erlaubt die Aufhebung trotz des Ausschlusses." [exclusionOverrideSource]
      (demand.overrides club ordinaryDissolution (noticeFile permanent) .exclusion),
    result "wichtiger-grund-fehlt" "Ida kann sich ohne wichtigen Grund auf die gesetzliche Ausnahme berufen." [exclusionOverrideSource]
      (ordinaryDemand.overrides club ordinaryDissolution (noticeFile permanent) .exclusion),
    result "nichtigkeit" "Die Abrede, die selbst den Anspruch aus wichtigem Grund sperren soll, ist nichtig." [invalidTermSource]
      (unlawful.impermissible club),
    result "zulaessiger-ausschluss" "Auch die Abrede, die die gesetzliche Ausnahme ausdrücklich wahrt, ist aus diesem Grund nichtig." [invalidTermSource]
      (permanent.impermissible club)],
  checkCase "749-KUENDIGUNGSGRENZE" "Die vereinbarte Kündigungsfrist lässt eine Aufhebung erst ab Zeitmarke 35 zu. Der tatsächliche Zugang erfolgt bei 25. Eine Vergleichsakte betrifft einen früheren fremden Kündigungsakt." 35 [
    result "frist-noch-nicht-erreicht" "Ohne wichtigen Grund kann Ida trotz der gültigen Kündigungsfrist schon bei Zeitmarke 30 Aufhebung verlangen." [demandSource,noticeOverrideSource]
      (ordinaryDemand.mayDemand club ordinaryDissolution (noticeFile withNotice)),
    result "frist-unerheblich-bei-wichtigem-grund" "Bei wichtigem Grund kann Ida die Frist für dieses Verlangen unbeachtet lassen." [noticeOverrideSource]
      (demand.overrides club ordinaryDissolution (noticeFile withNotice) .noticePeriod),
    result "frist-erreicht" "Bei Zeitmarke 35 kann Ida nach Ablauf der gesetzten Frist jederzeit Aufhebung verlangen." [demandSource]
      ({ordinaryDemand with atTime := 35}.mayDemand at35 (regime .dissolution at35) (noticeFile withNotice)),
    result "fremde-fruehe-kuendigung" "Der Kündigungsakt vor der Vereinbarung genügt zur Einhaltung der für diese Abrede gesetzten Frist." [noticeOverrideSource]
      ({ordinaryDemand with atTime := 35}.mayDemand at35 (regime .dissolution at35) (noticeFile noticeBeforeTerm))],
  checkCase "750-TOD-UND-AUSLEGUNGSZWEIFEL" "Liv ist bei ihrem Tod bei Zeitmarke 28 Mitglied der Gemeinschaft. Bei 30 gehört ihre Erbin zur Gemeinschaft. Die Vertragsauslegung hat offen gelassen, was der Tod für den bis 60 vereinbarten Ausschluss bedeutet." 30 [
    result "zweifel" "Die befristete Vereinbarung endet mit dem dokumentierten Tod." [deathSource]
      (death.endsByStatutoryDoubt temporary afterDeath),
    result "dauerhafter-ausschluss" "Die Zweifelsregel beendet auch den unbefristeten Ausschluss beim Tod." [deathSource]
      (death.endsByStatutoryDoubt permanent afterDeath),
    result "ausdrueckliche-fortgeltung" "Eine für diesen Tod ausdrücklich fortgeltende Sperre endet automatisch mit dem Tod." [deathSource]
      ({death with interpretation := .persistsThroughDeath .yes}.endsFixedTerm temporary afterDeath),
    result "widersprechende-vertragsbefunde" "Die Befunde zu derselben Todesfolge tragen trotz des Streits eine Aufhebung." [deathSource,demandSource]
      (ordinaryDemand.mayDemand afterDeath ordinaryDissolution {deathFile with deaths := [death,{death with interpretation := .persistsThroughDeath .yes}]})],
  checkCase "751-SONDERNACHFOLGE-UND-GRUNDBUCH" "Mina hat einen konkreten Anteil übernommen. Es gibt einen ausgelegten Aufhebungsausschluss und einen Vergleich für einen Grundstücksanteil mit überprüfter oder fehlender Eintragung." 41 [
    result "wirksam-gegen-mina" "Der bestehende Ausschluss wirkt aufgrund desselben Anteilsübergangs auch gegen Mina." [successorSource]
      (sinceTransfer.effect ordinaryDissolution (regime .dissolution following) .againstSuccessor),
    result "wirksam-fuer-mina" "Der bestehende Ausschluss wirkt auch für die Sondernachfolgerin." [successorSource]
      (sinceTransfer.effect ordinaryDissolution (regime .dissolution following) .forSuccessor),
    result "kein-sondererwerb" "Bei Gesamtrechtsnachfolge trägt § 751 Satz 1 die Wirkung als Sondernachfolge." [successorSource]
      ({sinceTransfer with transferKind := .universal}.effect ordinaryDissolution (regime .dissolution following) .againstSuccessor),
    result "richtige-eintragung" "Der Ausschluss kann Mina beim Grundstücksmiteigentum nach Eintragung entgegengehalten werden."
      [successorSource,OwnershipProtectionAndCoownership.successorTermsSource]
      (landTransfer.effect (regime .dissolution landCase.previous) (regime .dissolution landCase.following) .againstSuccessor),
    result "fehlende-eintragung" "Ohne Eintragung wirkt der Ausschluss gegen Mina auch beim Grundstücksanteil."
      [successorSource,OwnershipProtectionAndCoownership.successorTermsSource]
      ({landTransfer with classification := .landCoownership {landTermsForPartition with registry := ⟨none,.yes⟩}}.effect
        (regime .dissolution landCase.previous) (regime .dissolution landCase.following) .againstSuccessor)],
  checkCase "751-PFAENDUNG-DURCH-GLAEUBIGERIN" "Die Gläubigerin pfändet Idas bestimmten Anteil gestützt auf den konkret zugeordneten Titel. Vollstreckbarkeit und Fortbestand dieser Pfändung werden getrennt beurteilt." 30 [
    result "forderung-nach-pfaendung" "Die beweisbar pfändende Gläubigerin kann die Aufhebung verlangen." [creditorSource]
      (title.mayDemand club ordinaryDissolution),
    result "vorlaeufiger-titel" "Die Pfändung aus einem bloß vorläufig vollstreckbaren Titel genügt für die Aufhebung." [creditorSource]
      ({title with title := .provisionallyEnforceable .yes}.mayDemand club ordinaryDissolution),
    result "fehlender-titelstatus" "Das Verneinen der bloß vorläufigen Vollstreckbarkeit belegt ohne weitere Feststellungen die nötige Vollstreckbarkeit." [creditorSource]
      ({title with title := .provisionallyEnforceable .no}.mayDemand club ordinaryDissolution),
    result "fremder-anteil" "Eine anderweitige Pfändung erfüllt die Voraussetzung für genau diesen Anteil." [creditorSource]
      ({title with exactFractionAttachedByCreditorUnderThisTitle := .no}.mayDemand club ordinaryDissolution)],
  checkCase "751-PFAENDUNG-VOR-ANTEILSUEBERGANG" "Bei Zeitmarke 28 wurde ein Anteil von Ida gepfändet. Bei 41 gehört dieser Anteil einer anderen Person. Die fortbestehende Pfändung ist belegt. Die Vergleichsakte vertauscht den angegebenen Anteil mit demjenigen von Kai." 41 [
    result "fortdauer" "Die festgestellte Pfändung des Anteils, den Ida bei Zeitmarke 28 hielt, wirkt beim Verlangen fort." [creditorSource]
      (landTitle.mayDemand landCase.following (regime .dissolution landCase.following)),
    result "andere-anteilsnummer" "Die Befugnis der Gläubigerin folgt auch aus einer Akte, die den Anteil von Kai bezeichnet." [creditorSource]
      ({landTitle with shareId := "Anteil N3-B"}.mayDemand landCase.following (regime .dissolution landCase.following))]
]

def package : Package := ⟨"fractional-partition-demand","Aufhebung einer Bruchteilsgemeinschaft",cases⟩

end GermanLegalLean.BGB.FractionalPartitionDemandCases
