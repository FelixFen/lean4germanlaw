import GermanLegalLean.Statutes.BGB.JointRewardDistribution
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.BGB.PublicRewardCases

open PublicReward
open RewardAllocation
open JointRewardDistribution
open Obligations (Datum)
open PerformanceBreach (Occurrence)
open Std.Internal (Rat mkRat)

private def event (id : String) (atTime : Tick) : Occurrence := ⟨id,atTime,.yes⟩
private def unsettled (g : Guard) : Bool := !(g.established || g.established false)

private def assessedAt : Tick := 950
private def announcement : Announcement := {
  id := "Auslobung Fundstück A80"
  issuer := "Stiftung A80"
  published := event "Aushang in mehreren öffentlichen Schaukästen" 100
  manner := "Öffentlich zugängliche Schaukästen"
  task := .result "Rückgabe des bezeichneten Vermessungsinstruments"
  reward := .money (.found 10005)
  legalVersionApplies := .yes
  actuallyAndEffectivelyMadePublic := .yes
  promisesRewardForExactlyThisPerformance := .yes
  requiresOnlyOneRecipient := .no
  latestPerformance := .found none
  waiver := .noWaiver .yes }
private def finder (name : String) (mark : Tick) : Completion :=
  ⟨announcement.id,name,announcement.task.identity,event ("Rückgabe durch " ++ name) mark,.yes,.yes,.no,.unknown,.unknown⟩
private def first := finder "Mara" 220
private def later := finder "Ira" 410
private def coEarly := finder "Ira" 220
private def noRevocation : RevocationFile := ⟨announcement.id,[],.found assessedAt,.yes⟩
private def openRevocation : RevocationFile := {noRevocation with completeForThisPersonAndTask := .unknown}
private def publicRevocation (when : Tick) (same : Evidence) : Revocation :=
  ⟨announcement.id,announcement.issuer,.yes,.public "Aushang mit dem Widerruf" (event "Aushang des Widerrufs" when) same,.unknown,.unknown⟩
private def individualRevocation (when : Tick) : Revocation :=
  ⟨announcement.id,announcement.issuer,.yes,.particular first.person (event "Individuelle Mitteilung an Mara" 155)
    (some (.assessed ⟨"Individuelle Mitteilung an Mara",first.person,⟨155,when,.yes,.yes⟩,.yes⟩)),.unknown,.unknown⟩
private def withNotice (r : Revocation) : RevocationFile := {noRevocation with notices := [r]}
private def timelyAnnouncement : Announcement := {
  announcement with
  latestPerformance := .found (some 450)
  validPeriodAssignedForThisTask := .yes
  waiver := .doubt .yes }
private def explicitlyIrrevocable : Announcement := {announcement with waiver := .explicit .yes}
private def independentFile (others : Completion) (same : Evidence) : CompletedFile :=
  ⟨announcement.id,[⟨first,noRevocation⟩,⟨others,noRevocation⟩],.found assessedAt,.yes,same⟩
private def tied := independentFile coEarly .yes
private def contestedTie := independentFile coEarly .unknown
private def singlePerformance : CompletedFile := {tied with entries := [⟨first,noRevocation⟩]}
private def soleTrophy := {announcement with reward := .item "Bronzestatuette" .no}
private def onlyOne := {announcement with requiresOnlyOneRecipient := .yes}
private def lot : LotDraw := ⟨announcement.id,[first.person,coEarly.person],coEarly.person,event "Auslosung" 500,.yes,.unknown⟩
private def contribution (who details : String) (when : Tick) : Contribution :=
  ⟨announcement.id,who,details,event ("Beitrag von " ++ who) when,.yes⟩
private def joint : JointCase := ⟨{first with independentlyPerformed := .no},noRevocation,
  [contribution first.person "Ortung des vermissten Gegenstands" 145,contribution later.person "Bergung des Gegenstands" 210],.yes,.yes⟩
private def shares : List Share := [⟨first.person,mkRat 2 5⟩,⟨later.person,mkRat 3 5⟩]
private def issuerAllocation : Allocation := ⟨announcement.id,announcement.issuer,event "Verteilung bekannt gegeben" 580,
  shares,.yes,.no⟩
private def unfair := {issuerAllocation with manifestlyInequitable := .yes}
private def omitted := {unfair with
  shares := [⟨first.person,mkRat 1 1⟩]
  consideredIndividualContributionsEquitably := .no}
private def court : Judgment := ⟨announcement.id,unfair.announcedAllocation.name,event "Urteil über den Anteil" 750,
  [⟨first.person,mkRat 1 5⟩,⟨later.person,mkRat 4 5⟩],.yes⟩
private def dispute : Dispute := ⟨announcement.id,issuerAllocation.announcedAllocation.name,first.person,
  event "Mara weist Verteilung zurück" 610,.yes,.found none⟩
private def settled := {dispute with settled := .found (some (event "Beteiligte klären den Streit" 830))}
private def jointDraw := {lot with performed := event "Preis wird unter den Beitragenden ausgelost" 330}
private def otherNotice (who : String) (when : Tick) : Revocation :=
  let message := "Individuelle Mitteilung an " ++ who
  ⟨announcement.id,announcement.issuer,.yes,.particular who (event message 160)
    (some (.assessed ⟨message,who,⟨160,when,.yes,.yes⟩,.yes⟩)),.unknown,.unknown⟩
private def anotherContributorRevoked : JointCase := {joint with
  revocations.notices := [otherNotice later.person 195]}

set_option maxRecDepth 16000
set_option maxHeartbeats 45000000

theorem a_public_performance_can_be_rewarded_without_knowledge_or_reliance :
    first.awarenessOfAndRelianceOnPublicPromise = .no ∧
    (first.qualifies announcement noRevocation assessedAt).established ∧
    ({first with actOrResult := "Entfernt ähnlicher Gegenstand"}.satisfies announcement assessedAt).established false ∧
    ({first with awarenessOfAndRelianceOnPublicPromise := .unknown}.qualifies announcement noRevocation assessedAt).established ∧
    ({first with legallyIsExactlyTheAnnouncedPerformance := .no}.satisfies announcement assessedAt).established false :=
  by decide +kernel

theorem revocation_requires_the_route_and_its_effect_before_the_performance :
    ((publicRevocation 180 .yes).effectiveAgainst announcement first assessedAt).established ∧
    (first.qualifies announcement (withNotice (publicRevocation 180 .yes)) assessedAt).established false ∧
    (first.qualifies announcement (withNotice (publicRevocation 250 .yes)) assessedAt).established ∧
    (first.qualifies announcement (withNotice (publicRevocation 180 .no)) assessedAt).established ∧
    ((individualRevocation 200).effectiveAgainst announcement first assessedAt).established ∧
    ((individualRevocation 240).effectiveAgainst announcement first assessedAt).established false ∧
    unsettled (first.qualifies announcement openRevocation assessedAt) :=
  by decide +kernel

theorem a_valid_deadline_can_make_the_promise_irrevocable_even_with_an_incomplete_file :
    (timelyAnnouncement.waivesRevocation assessedAt).established ∧
    (explicitlyIrrevocable.waivesRevocation assessedAt).established ∧
    (first.qualifies timelyAnnouncement openRevocation assessedAt).established ∧
    ((publicRevocation 180 .yes).effectiveAgainst timelyAnnouncement first assessedAt).established false ∧
    ({timelyAnnouncement with waiver := .contrary .yes}.waivesRevocation assessedAt).established false ∧
    unsettled ({timelyAnnouncement with validPeriodAssignedForThisTask := .unknown}.waivesRevocation assessedAt) :=
  by decide +kernel

theorem first_performance_shares_and_lot_have_distinct_eligible_cases :
    ((independentFile later .unknown).priorRecipient announcement first.person assessedAt).established ∧
    ((independentFile later .unknown).priorRecipient announcement later.person assessedAt).established false ∧
    (singlePerformance.priorRecipient announcement first.person assessedAt).established false ∧
    (first.qualifies announcement noRevocation assessedAt).established ∧
    ((tied.earliest announcement assessedAt).equalShare first.person announcement.reward .no equalSource).2 = some (mkRat 1 2) ∧
    (((tied.earliest announcement assessedAt).soleWinner first.person)).established false ∧
    unsettled ((contestedTie.earliest announcement assessedAt).soleWinner first.person) ∧
    (((independentFile coEarly .no).earliest announcement assessedAt).equalShare first.person announcement.reward .no equalSource).1.established false ∧
    (lot.drawnWinner (tied.earliest soleTrophy assessedAt) coEarly.person soleTrophy.reward .no assessedAt RewardAllocation.lotSource).established ∧
    (lot.drawnWinner (tied.earliest onlyOne assessedAt) coEarly.person onlyOne.reward .yes assessedAt RewardAllocation.lotSource).established ∧
    (lot.drawnWinner (tied.earliest announcement assessedAt) coEarly.person announcement.reward .no assessedAt RewardAllocation.lotSource).established false :=
  by decide +kernel

theorem equitable_distribution_and_a_judicial_replacement_preserve_allocated_amounts :
    (Allocation.mustAllocateEquitably joint announcement assessedAt).established ∧
    (issuerAllocation.fulfilsEquitableDuty joint announcement assessedAt).established ∧
    (issuerAllocation.monetaryShare first.person joint announcement assessedAt) = some (mkRat 4002 1) ∧
    (unfair.binding joint announcement assessedAt).established false ∧
    (unfair.nonbindingForManifestInequity joint announcement assessedAt).established ∧
    (unfair.judicialAllocationNecessary joint announcement assessedAt).established ∧
    (court.binding unfair joint announcement assessedAt).established ∧
    (court.monetaryShare later.person unfair joint announcement assessedAt) = some (mkRat 8004 1) ∧
    ({court with replacedDistribution := "Fremde Entscheidung"}.binding unfair joint announcement assessedAt).established false :=
  by decide +kernel

theorem dispute_deposit_and_special_lot_are_scoped_to_the_actual_contributors :
    (dispute.mayRefusePerformance issuerAllocation joint announcement assessedAt).established ∧
    (dispute.mayDemandDeposit later.person issuerAllocation joint announcement assessedAt).established ∧
    (dispute.mayDemandDeposit "Dritte Person" issuerAllocation joint announcement assessedAt).established false ∧
    (settled.mayRefusePerformance issuerAllocation joint announcement assessedAt).established false ∧
    (joint.needsLot soleTrophy assessedAt).established ∧
    (joint.lotWinner soleTrophy assessedAt jointDraw later.person).established ∧
    (Allocation.mustAllocateEquitably joint soleTrophy assessedAt).established false ∧
    ({joint with contributors := joint.contributors.drop 1}.qualifies announcement assessedAt).established false :=
  by decide +kernel

theorem an_omission_from_an_announced_distribution_does_not_block_correction_or_deposit :
    (omitted.proposed joint announcement assessedAt).established ∧
    (omitted.binding joint announcement assessedAt).established false ∧
    (omitted.nonbindingForManifestInequity joint announcement assessedAt).established ∧
    (court.binding omitted joint announcement assessedAt).established ∧
    (dispute.mayRefusePerformance omitted joint announcement assessedAt).established ∧
    (dispute.mayDemandDeposit later.person omitted joint announcement assessedAt).established :=
  by decide +kernel

theorem specifically_proved_revocation_for_a_second_contributor_blocks_joint_payment_to_all :
    ((otherNotice later.person 195).effectiveAgainst announcement
      {joint.completion with person := later.person} assessedAt).established ∧
    unsettled (anotherContributorRevoked.qualifies announcement assessedAt) ∧
    (issuerAllocation.monetaryShare later.person anotherContributorRevoked announcement assessedAt) = none ∧
    ({joint with revocations.notices := [otherNotice later.person 221]}.qualifies announcement assessedAt).established ∧
    ({joint with revocations.notices := [otherNotice "Unbeteiligte Dritte" 195]}.qualifies announcement assessedAt).established :=
  by decide +kernel

private def finding (id : String) (sources : List String) (outcome : String) (g : Guard) : Branch String :=
  ⟨id,sources,announcement.id,outcome,g,none⟩
private def exhibit (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨id,description,findings,some assessedAt,[],[]⟩

private def revocationFindings (r : Revocation) : List (Branch String) :=
  let sources := untilActionSource :: match r.route with
    | .public .. => [sameWaySource]
    | .particular .. => [specialNoticeSource]
    | .unknown | .disputed => []
  [finding "widerruf" sources "Für die Vornahme wirksamer Widerruf"
    (r.effectiveAgainst announcement first assessedAt),
  finding "entitlement" [promiseSource,untilActionSource] "Erfüllung der Auslobung durch Mara"
    (first.qualifies announcement (withNotice r) assessedAt)]

def cases : List PackageCase := [
  exhibit "657-OHNE-KENNTNIS" "Mara gibt das bestimmte Gerät zurück und kennt die öffentlich versprochene Belohnung nicht." [
    finding "leistung" [promiseSource,independentSource] "Ausgelobter Erfolg ist für Mara erfüllt"
      (first.qualifies announcement noRevocation assessedAt)],
  exhibit "657-FREMDER-GEGENSTAND" "Zurückgegeben wird ein ähnliches, anderes Gerät." [
    finding "leistung" [promiseSource] "Ausgelobter Erfolg ist erfüllt"
      ({first with actOrResult := "Anderes Gerät"}.satisfies announcement assessedAt)],
  exhibit "658-OEFFENTLICH-ERFOLGREICH" "Der Auslobende veröffentlicht den Widerruf in derselben Weise noch vor Rückgabe."
    (revocationFindings (publicRevocation 180 .yes)),
  exhibit "658-SPAETER-WIDERRUF" "Die Rückgabe ist vor dem nachweislich gleichartigen Widerruf erfolgt."
    (revocationFindings (publicRevocation 250 .yes)),
  exhibit "658-FALSCHE-VEROEFFENTLICHUNG" "Der Widerruf benutzt nach rechtlicher Prüfung eine andere Bekanntmachungsweise."
    (revocationFindings (publicRevocation 180 .no)),
  exhibit "658-BESONDERE-MITTEILUNG" "Mara bekommt den Widerruf als besondere Mitteilung vor Rückgabe rechtlich wirksam."
    (revocationFindings (individualRevocation 200)),
  exhibit "658-BESONDERE-MITTEILUNG-SPAET" "Die Mitteilung wird frühzeitig abgegeben. Ihr maßgeblicher Zugang liegt nach der Rückgabe."
    (revocationFindings (individualRevocation 240)),
  exhibit "658-AKTE-OFFEN" "Nach dem belegten Erfolg ist die Akte möglicher Widerrufe vor diesem Zeitpunkt nicht vollständig." [
    finding "entitlement" [untilActionSource] "Kein entsprechender Widerruf sperrt den Anspruch"
      (first.qualifies announcement openRevocation assessedAt)],
  exhibit "658-FRIST-ZWEIFELSREGEL" "Eine verbindliche Leistungsfrist ist bestimmt. Die Auslegung lässt die Widerruflichkeit zweifelhaft." [
    finding "unwiderruflich" [fixedTimeSource] "Verzicht nach der gesetzlichen Zweifelsregel"
      (timelyAnnouncement.waivesRevocation assessedAt),
    finding "widerruf" [fixedTimeSource,untilActionSource] "Ansonsten rechtzeitiger Aushang widerruft die Auslobung"
      ((publicRevocation 180 .yes).effectiveAgainst timelyAnnouncement first assessedAt)],
  exhibit "658-VERZICHT-AUSDRUECKLICH" "Die öffentliche Auslobung enthält einen rechtswirksamen ausdrücklichen Verzicht." [
    finding "verzicht" [expressWaiverSource] "Die Auslobung ist unwiderruflich"
      (explicitlyIrrevocable.waivesRevocation assessedAt)],
  exhibit "659-ERSTE-VORNAHME" "Zwei eigenständige Vornahmen sind bis zur maßgeblichen Zeit vollständig erfasst." [
    finding "mara" [firstSource] "Mara erhält allein die Belohnung"
      ((independentFile later .unknown).priorRecipient announcement first.person assessedAt),
    finding "ira" [firstSource] "Ira erhält allein die Belohnung"
      ((independentFile later .unknown).priorRecipient announcement later.person assessedAt)],
  exhibit "659-KEINE-WIEDERHOLUNG" "Nur Mara hat das Gerät abgegeben. Die vollständige Akte enthält keine weitere Vornahme." [
    finding "vergleich" [firstSource] "Die besondere Vorrangregel für mehrere Vornahmen ist einschlägig"
      (singlePerformance.priorRecipient announcement first.person assessedAt),
    finding "einzelleistung" [promiseSource] "Mara erfüllt die Auslobung durch die bekannte einzelne Leistung"
      (first.qualifies announcement noRevocation assessedAt)],
  exhibit "659-GLEICHZEITIG-UND-OFFEN" "Zwei erste Leistungen tragen dieselbe Zeitmarke. Die Prüfungen vergleichen belegte echte Gleichzeitigkeit und offenen Zeitbezug." [
    finding "haelfte" [equalSource] "Mara erhält die Hälfte"
      ((tied.earliest announcement assessedAt).equalShare first.person announcement.reward .no equalSource).1,
    finding "prioritaet" [firstSource] "Mara erhält bei ungeklärter Reihenfolge die ganze Belohnung"
      (contestedTie.priorRecipient announcement first.person assessedAt)],
  exhibit "659-LOS" "Die gleichzeitige Leistung betrifft wahlweise eine unteilbare Statuette oder einen ausdrücklich einzigen Preisträger." [
    finding "unteilbar" [RewardAllocation.lotSource] "Das Los weist die Statuette Ira zu"
      (lot.drawnWinner (tied.earliest soleTrophy assessedAt) coEarly.person soleTrophy.reward .no assessedAt RewardAllocation.lotSource),
    finding "einzelpreis" [RewardAllocation.lotSource] "Das Los weist den vorbehaltenen Einzelpreis Ira zu"
      (lot.drawnWinner (tied.earliest onlyOne assessedAt) coEarly.person onlyOne.reward .yes assessedAt RewardAllocation.lotSource)],
  exhibit "660-GEMEINSAME-VERTEILUNG" "Zwei Beiträge verursachen gemeinsam den Erfolg. Die geprüfte Verteilung beträgt zwei Fünftel und drei Fünftel." [
    finding "pflicht" [equitableSource] "Der Auslobende muss die Belohnung nach billigem Ermessen verteilen"
      (Allocation.mustAllocateEquitably joint announcement assessedAt),
    finding "erfuellt" [equitableSource] "Diese Verteilung berücksichtigt die individuellen Beiträge nach billigem Ermessen"
      (issuerAllocation.fulfilsEquitableDuty joint announcement assessedAt)],
  exhibit "660-URTEIL-ERSETZT" "Die zuerst getroffene Verteilung ist offenbar unbillig. Später setzt ein Urteil andere Anteile fest." [
    finding "auslobender" [manifestSource] "Die offenbar unbillige Verteilung bindet"
      (unfair.binding joint announcement assessedAt),
    finding "unverbindlich" [manifestSource] "Die betreffende Verteilung ist wegen offenbarer Unbilligkeit unverbindlich"
      (unfair.nonbindingForManifestInequity joint announcement assessedAt),
    finding "urteil" [courtSource] "Das konkrete Urteil ersetzt die beanstandete Verteilung"
      (court.binding unfair joint announcement assessedAt)],
  exhibit "660-STREIT-UND-HINTERLEGUNG" "Eine Beteiligte weist die Verteilung zurück. Der Vergleichsfall enthält eine spätere Erledigung." [
    finding "verweigern" [refusalSource] "Der Auslobende darf während des Streits zurückhalten"
      (dispute.mayRefusePerformance issuerAllocation joint announcement assessedAt),
    finding "hinterlegen" [depositSource] "Ira kann Hinterlegung für beide Beteiligten verlangen"
      (dispute.mayDemandDeposit later.person issuerAllocation joint announcement assessedAt),
    finding "nach-erledigung" [refusalSource] "Das Zurückbehaltungsrecht dauert trotz der Erledigung fort"
      (settled.mayRefusePerformance issuerAllocation joint announcement assessedAt)],
  exhibit "660-UEBERGANGENE-BETEILIGTE" "Der Auslobende benennt allein Mara und übergeht Ira trotz ihres mitursächlichen Beitrags. Die Verteilung ist ausdrücklich als offenbar unbillig festgestellt." [
    finding "entscheidung" [equitableSource] "Der Auslobende hat tatsächlich eine Verteilung getroffen"
      (omitted.proposed joint announcement assessedAt),
    finding "unverbindlich" [manifestSource] "Die Verteilung bindet wegen offenbarer Unbilligkeit nicht"
      (omitted.nonbindingForManifestInequity joint announcement assessedAt),
    finding "urteil" [courtSource] "Das konkrete Urteil ersetzt auch die unvollständige Verteilung"
      (court.binding omitted joint announcement assessedAt),
    finding "verweigern" [refusalSource] "Der Auslobende darf für den laufenden Verteilungsstreit die Erfüllung verweigern"
      (dispute.mayRefusePerformance omitted joint announcement assessedAt),
    finding "hinterlegung" [depositSource] "Ira darf trotz ihres Übergehens Hinterlegung für alle verlangen"
      (dispute.mayDemandDeposit later.person omitted joint announcement assessedAt)],
  exhibit "660-PERSOENLICHER-WIDERRUF-WIDERSPRUCH" "Ein konkreter Widerruf wurde Ira vor gemeinsamem Erfolg wirksam zugestellt. Zugleich ist für denselben Beteiligtenkreis volle Berechtigung eingegeben." [
    finding "beteiligte" [equitableSource,untilActionSource] "Mara und Ira sind im bezeichneten Kreis weiterhin beide zur Belohnung berechtigt"
      (anotherContributorRevoked.qualifies announcement assessedAt),
    finding "anteil" [equitableSource] "Die eingegebene Verteilung an beide Beteiligten ist im vollen Umfang verbindlich"
      (issuerAllocation.binding anotherContributorRevoked announcement assessedAt)],
  exhibit "660-LOS-STATUETTE" "Mara und Ira bewirken den ausgelobten Erfolg gemeinsam. Die Statuette ist unteilbar." [
    finding "los" [JointRewardDistribution.lotSource,RewardAllocation.lotSource] "Ein gesetzlich gebotenes Los bestimmt Ira"
      (joint.lotWinner soleTrophy assessedAt jointDraw later.person)]]

def package : Package := ⟨"public-reward-and-allocation","Auslobung, Widerruf und Verteilung nach §§ 657–660 BGB",cases⟩

end GermanLegalLean.BGB.PublicRewardCases
