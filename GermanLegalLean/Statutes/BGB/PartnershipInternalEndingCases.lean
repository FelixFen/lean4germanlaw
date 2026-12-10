import GermanLegalLean.Statutes.BGB.PartnershipInternalEffects
import GermanLegalLean.Statutes.BGB.PartnershipInternalMemberExit
import GermanLegalLean.Statutes.BGB.PartnershipFormationAndSeatCases

namespace GermanLegalLean.BGB.PartnershipInternalEndingCases

open PartnershipFormationAndSeat (Company)
open PartnershipFormationAndSeatCases (isOpen rebutted subject time)
open PartnershipInternalScope (InternalContext)
open PartnershipInternalEnding PartnershipInternalEffects PartnershipInternalMemberExit
open PartnershipLiquidationBasis (MemberAt)
open PartnershipMembershipTermination (Notice NoticeKey PrivateClaimKey)
open PartnershipQualifiedResolutions (Motion MajorityReview)
open PartnershipManagement (Ballot BallotChoice Resolution)
open PartnershipLiquidationOperations (PendingTask LinkedNewBusiness)
open PartnershipLiquidationAccounting (CreditorPosition ContributionPosition CreditorStageClosed Ledger AllocationWeights DistributionReady)
open PartnershipExitAccounting (AccountKey Remedy Terms Amount BalanceEntry)
open Std.Internal (Rat mkRat)

private def c : Company := rebutted
private def interior (t : Tick) : InternalContext := ⟨subject,t,.notEntered subject .society t .yes,.yes,.yes⟩
private def memberAt (person : String) (t : Tick) : MemberAt := ⟨subject,person,t,.yes⟩

private def endCase (ground : TerminationGround) : EndingCase := ⟨interior ground.event.atTime,ground,.found none,.yes⟩
private def endOfTerm := endCase (.expiry (time "Die vertragliche Dauer läuft ab" 30) .yes)
private def byDeath := endCase (.death (memberAt "Alma" 30) (time "Alma ist verstorben" 30))
private def byInsolvency := endCase (.memberInsolvency (memberAt "Alma" 30)
  (time "Belegter Eröffnungsbeschluss über Almas Vermögen" 30) "AG Köln" "IN 735/27" .yes)
private def byPurpose (reached impossible : Evidence) (positive : Bool) :=
  endCase (.purpose (time "Festgestellter Zustand des vereinbarten Projekts" 30) c.formation.purpose reached impossible positive .yes)

private def ballot (person : String) (v : BallotChoice) (t : Tick) : Ballot :=
  ⟨person,.yes,v,.found (time ("Wirksame Stimme " ++ person) t),.yes,.unknown⟩
private def motion (q : PartnershipQualifiedResolutions.Subject) (id : String) (t : Tick) : Motion :=
  let people := c.formation.founders
  let resolution : Resolution := ⟨subject,id,time id t,⟨subject,t,people,.yes⟩,
    [ballot "Alma" .yes (t - 4),ballot "Béa" .yes (t - 3),ballot "Caro" .no (t - 2)],.yes⟩
  ⟨resolution,q,.yes⟩
private def majority (m : Motion) (against : Nat) : MajorityReview :=
  ⟨⟨subject,m.vote.motion,time ("Mehrheitsklausel für " ++ m.vote.motion) 13,"Wirksame Klausel zu Mehrheitsbeschlüssen",.yes,.unknown,.unknown⟩,
    [⟨"Alma","Wirksame Stimme Alma",2,.yes⟩,⟨"Béa","Wirksame Stimme Béa",1,.yes⟩,⟨"Caro","Wirksame Stimme Caro",against,.yes⟩],
    .yes,.yes,[]⟩
private def resolved (against : Nat) :=
  let m := motion .dissolution "Beendigung beschlossen" 30
  endCase (.resolution m (.majority (majority m against)))

private def declaration (who : String) : NoticeKey :=
  ⟨⟨subject,"Alma","Almas Mitgliedschaft K83"⟩,who,"Béa und Caro","Kündigung " ++ who⟩
private def noticeBy (who : String) : InternalNotice :=
  let key := declaration who
  let notice : Notice := ⟨key,time ("Abgabe durch " ++ who) 20,time ("Zugang der Erklärung von " ++ who) 24,
    .separatelyEstablished key.declaration key.recipient 24 .yes,.unknown,.unknown⟩
  ⟨interior 30,memberAt "Alma" 24,notice,time "Kalenderjährliches Ende" 30,.yes,.yes,.unknown⟩
private def byMember :=
  let n := noticeBy "Alma"
  endCase (.byMember n (.defaultOrdinary .yes .yes ⟨n.notice.key,26,n.result,.yes⟩))

private def creditor : PrivateClaimKey := ⟨"Alma","Egon","Egon hat eine titulierte Forderung gegen Alma"⟩
private def creditorNotice : InternalCreditorNotice :=
  let n := noticeBy creditor.creditor
  let failure := time "Vollstreckungsversuch in Almas bewegliches Vermögen scheitert" 15
  let levy := time "Almas privater Auseinandersetzungsanspruch wird gepfändet" 18
  ⟨n,creditor,⟨creditor,"Vollstreckbarer Titel gegen Alma",time "Titel ist vollstreckbar" 12,.yes⟩,
    ⟨creditor,failure,.yes,.yes⟩,⟨subject,creditor,n.notice.key.member.episode,"Almas konkreter privater Auseinandersetzungsanspruch",levy,.yes,.yes⟩,
    ⟨creditor,failure.name,levy.name,13,.yes⟩,⟨n.notice.key,26,n.result,.yes⟩,.yes,.unknown,.unknown,.unknown⟩
private def byCreditor (n : InternalCreditorNotice) := endCase (.byCreditor n)

private def continuing : ContinuanceClause := ⟨byDeath.key,"Fortsetzung nach Tod eines Mitglieds",
  time "Vertragliche Fortsetzung bei Tod vereinbart" 12,.yes,.unknown,.unknown,.yes⟩
private def remains := {byDeath with clause := .found (some continuing)}

private def advice : InterimNotice := ⟨byDeath.key,"Alma","Martha",memberAt "Béa" 30,.yes,
  .found (time "Todesanzeige geht Béa tatsächlich zu" 31),.yes,.unknown⟩
private def protecting : InterimProtection :=
  ⟨byDeath.key,"Martha",.heir "Alma" .yes,"Sicherung der Werkzeuge","Schutz eines gemeinsamen Werkzeugbestands",
    time "Vorläufige Sicherung der Werkzeuge geprüft" 33,.yes,.yes,.unknown,.stillNotPossibleThrough 34 .yes,.unknown,.unknown⟩
private def oldPower : TemporaryInternalPower :=
  ⟨byDeath.key,protecting.business,"Alma","Befugnis zur Sicherung der Werkzeuge",time "Befugnis für Alma wirksam übertragen" 14,.yes,.yes,.unknown⟩
private def otherProtects : InterimProtection := {protecting with
  person := "Béa"
  role := .otherMember (memberAt "Béa" 30)
  otherRemainsMemberForThisMeasure := .yes}
private def insolvencyProtection := {otherProtects with ending := byInsolvency.key}
private def prior : EarlierInternalAuthority :=
  ⟨byInsolvency.key,"Béa",protecting.business,"Teilnahme an Sicherungsmaßnahmen",time "Eigene Befugnis für Béa seit dem 17. Ereignis" 17,.yes,.yes,.unknown⟩

private def resumption : ContinuanceDecision :=
  let m := motion .continuation "Fortsetzung nach Wegfall des Hindernisses" 44
  ⟨(byPurpose .no .yes false).key,interior 44,m,.majority (majority m 1),
    .earlierIndependentAct (time "Alle tragenden Hindernisse fallen vor Fortsetzung weg" 38) .unknown .unknown,.yes,.yes,.unknown⟩

private def winding : InteriorSettlement := ⟨endOfTerm,45,.yes⟩
private def project (q : SettlementRule) (position : String) (people : List String) : CorrespondingSettlement :=
  ⟨winding,q,45,position,people,.yes,.yes⟩
private def task : PendingTask := ⟨winding.stage,"T-8","Ein privater Auftrag der Mitglieder läuft bei Vertragsende noch",
  .endPendingBusiness,time "Fortbestehender Auftrag wurde erfasst" 25,.yes,.yes⟩
private def taskNeed : LinkedNewBusiness := ⟨winding.stage,task.id,"Betroffene Mitglieder bestellen einen Transport zur Abwicklung",
  time "Der abwicklungsbezogene Transportauftrag kommt zustande" 35,.yes,.unknown⟩
private def creditorSet : CreditorPosition := ⟨winding.stage,"D-8","Dalia",time "Konkrete private fällige Verbindlichkeit ist festgestellt" 35,
  .satisfy,.found 30000,.yes,.yes⟩
private def contribution : ContributionPosition := ⟨winding.stage,"B-8","Béa",time "Privater Geldbeitrag von Béa ist belegt" 22,
  .cash (.found 45000),.found 0,.yes,.yes⟩
private def creditorStage : CreditorStageClosed := ⟨winding.stage,time "Alle vorrangigen Forderungen erledigt" 38,.yes,.yes⟩
private def ledger : Ledger := ⟨winding.stage,"Rechnung R-8",.found 225000,[creditorSet],[contribution],.yes,.yes⟩
private def finishStage : DistributionReady := ⟨winding.stage,ledger.id,time "Privat gebundene Beiträge rechtlich erstattet" 43,.yes,.yes⟩
private def ratio : AllocationWeights := ⟨winding.stage,ledger.id,[⟨"Alma",3⟩,⟨"Béa",2⟩,⟨"Caro",0⟩],.yes,.yes⟩
private def deficit := {ledger with remainingPoolBeforeListedAllocations := .found 10000}

private def expulsionVote : InternalExpulsion :=
  let k := (declaration "Alma").member
  let deliberatelyBreached := time "Alma unterlässt die verbindliche Lagerwartung" 19
  ⟨interior 32,⟨⟨k,"Ausschlussbeschluss wegen wiederholter Pflichtverletzung"⟩,time "Die anderen beschließen Almas Ausschluss" 32,
    ⟨subject,32,["Alma","Béa","Caro"],.yes⟩,["Béa","Caro"],.yes,.defaultUnanimity .yes,
    .intentionalBreach ⟨k,"Alma","Vertraglich wesentliche regelmäßige Lagerwartung",deliberatelyBreached,.yes,.yes,
      ⟨subject,"Alma",19,.yes⟩⟩ .yes,.yes⟩⟩
private def removed : EffectiveExpulsion :=
  let receipt := time "Ausschlussmitteilung geht Alma tatsächlich und rechtswirksam zu" 36
  ⟨expulsionVote,expulsionVote.vote.key,"Alma",receipt,.yes,.unknown,.communicated "Alma" receipt .yes .unknown .unknown⟩
private def exitKey : AccountKey := ⟨removed.key.membership,removed.effective.name,removed.effective.atTime⟩
private def exitChecked : InternalExit := ⟨exitKey,.exclusion removed,.yes⟩
private def party (remedy : Remedy) (item : String) : PrivateExitParty :=
  ⟨exitKey,memberAt "Béa" 36,remedy,item,.yes⟩
private def defaultFor (r : Remedy) : Terms := ⟨exitKey,r,"Der konkrete Vertrag lässt diese Rechtsfolge gelten",.yes⟩
private def debt : PersonalExitDebt :=
  ⟨exitKey,"Persönliche Werkstattschuld P-6","Werkstatt Fritz","Alma",time "Alma verpflichtet sich persönlich wegen des Innenprojekts" 16,
    .unknown,.yes,.yes⟩
private def release : InteriorRelease := ⟨exitChecked,defaultFor .release,debt,party .release debt.id⟩
private def estimated : InteriorCompensation :=
  ⟨exitChecked,defaultFor .compensation,
    ⟨⟨exitKey,"Almas konkret bewertete Beteiligung",36⟩,.yes,.estimate "Schätzung des privaten Beteiligungswerts" ⟨945,"EUR"⟩ .yes .yes⟩,
    party .compensation "Almas konkret bewertete Beteiligung",.yes⟩
private def line (id : String) (amount : Rat) : BalanceEntry := ⟨exitKey,id,.found ⟨amount,"EUR"⟩,36,.yes⟩
private def exitDeficit : InteriorExitDeficit := ⟨exitChecked,defaultFor .deficit,
  ⟨exitKey,36,"EUR",[line "privater Vermögenswert V-5" 150],[line "private Schuld S-5" 1050],.yes⟩,
  "Ausgleich des privaten Ausscheidensfehlbetrags",party .deficit "Ausgleich des privaten Ausscheidensfehlbetrags",.yes,
  .otherwiseLegallyEstablished exitKey "Verlustquote von einem Drittel" (mkRat 1 3) .yes⟩

private def natEquals (n x : Nat) : Guard := .check s!"Errechneter Betrag ist genau {n} Cent" (n == x)
private def ratEquals (n x : Rat) : Guard := .check s!"Errechneter Anteil ist genau {n} Cent" (n == x)
private def euros (n : Rat) (x : Amount) : Guard := .check s!"Errechnete Leistung beträgt genau {n} EUR" (x.units == n && x.currency == "EUR")

set_option maxRecDepth 35000
set_option maxHeartbeats 190000000

theorem ending_depends_on_exact_time_membership_motion_and_purpose :
    (endOfTerm.endedOnThisGround c 42).established ∧
    (endOfTerm.endedOnThisGround c 29).established false ∧
    ((resolved 1).endedOnThisGround c 42).established ∧
    ((resolved 2).endedOnThisGround c 42).established false ∧
    (byDeath.endedOnThisGround c 42).established ∧
    (byInsolvency.endedOnThisGround c 42).established ∧
    ((byPurpose .yes .no true).endedOnThisGround c 42).established ∧
    ((byPurpose .no .yes false).endedOnThisGround c 42).established ∧
    isOpen ((byPurpose .unknown .no true).endedOnThisGround c 42) ∧
    (remains.memberLeavesInstead c 42 "Alma").established ∧
    (remains.memberLeavesInstead c 42 "Béa").established false ∧
    (remains.endedOnThisGround c 42).established false := by decide +kernel

theorem termination_notices_need_the_right_member_and_the_right_private_attachment :
    (byMember.endedOnThisGround c 42).established ∧
    ((byCreditor creditorNotice).endedOnThisGround c 42).established ∧
    ((byCreditor {creditorNotice with attachment.validAttachmentForThisSettlementClaim := .no}).endedOnThisGround c 42).established false ∧
    isOpen ((byCreditor {creditorNotice with retrospective.legallyDeterminedSixMonthsBeforeShareLevy := .unknown}).endedOnThisGround c 42) ∧
    isOpen ((byCreditor {creditorNotice with notice.correctInternalAddresseesReceivedNotice := .unknown}).endedOnThisGround c 42) := by decide +kernel

theorem temporary_protection_and_continuation_distinguish_authority_and_timing :
    (advice.advisedPromptly byDeath c 44).established ∧
    (protecting.mustActForNow byDeath c).established ∧
    (oldPower.preserved protecting byDeath c).established ∧
    isOpen ({oldPower with assignedAt := byDeath.ground.event}.preserved protecting byDeath c) ∧
    (otherProtects.otherMayActForNow byDeath c).established ∧
    isOpen (insolvencyProtection.mustActForNow byInsolvency c) ∧
    ({insolvencyProtection with priorInsolvencyAuthority := .found prior}.otherMayActForNow byInsolvency c).established ∧
    isOpen ({insolvencyProtection with priorInsolvencyAuthority := .found {prior with granted := byInsolvency.ground.event}}.mustActForNow byInsolvency c) ∧
    (resumption.continues (byPurpose .no .yes false) c 47).established ∧
    ({resumption with internalCloseoutIsNotFinallyCompleted := .no}.continues (byPurpose .no .yes false) c 47).established false := by decide +kernel

theorem private_settlement_reuses_priority_payback_and_exact_shares :
    (winding.owedBetweenMembers c).established ∧
    ((project .windingUpTasks task.id ["Béa","Caro"]).ongoingTask c task).established ∧
    ((project .windingUpTasks task.id ["Béa","Caro"]).relatedNewBusiness c task taskNeed).established ∧
    ((project .priority creditorSet.debt ["Dalia","Béa"]).privateCreditorPriority c creditorSet .satisfy (natEquals 30000)).established ∧
    ((project .repayment contribution.position ["Béa"]).privateReimbursement c contribution creditorStage (natEquals 45000)).established ∧
    ((project .surplus ledger.id ["Alma","Béa","Caro"]).privateSurplus c ledger finishStage ratio "Alma" (ratEquals 90000)).established ∧
    ((project .deficit deficit.id ["Alma","Béa","Caro"]).privateDeficit c deficit ratio "Béa" (ratEquals 26000)).established ∧
    ((project .priority creditorSet.debt [subject.company]).privateCreditorPriority c creditorSet .satisfy (natEquals 30000)).established false ∧
    isOpen ((project .surplus ledger.id ["Alma","Béa","Caro"]).privateSurplus c
      {ledger with allRelevantPositionsIncluded := .unknown} finishStage ratio "Alma" (ratEquals 90000)) := by decide +kernel

theorem exclusion_and_private_exit_claims_need_distinct_legal_and_numerical_inputs :
    (expulsionVote.qualified c).established ∧
    ({expulsionVote with vote.votedInFavour := ["Alma","Béa"]}.qualified c).established false ∧
    isOpen ({expulsionVote with vote.cause := .unknown}.qualified c) ∧
    (exitChecked.confirmed c 44).established ∧
    isOpen ({removed with route := .unknown}.ended c 44) ∧
    (release.owed c 44).established ∧
    ({release with party.counterparty.person := subject.company}.owed c 44).established false ∧
    (release.mayGiveSecurity c 44 ⟨exitKey,debt.id,44,.yes⟩).established ∧
    (release.mayGiveSecurity c 44 ⟨exitKey,debt.id,44,.no⟩).established false ∧
    (estimated.estimateUsed c 44).established ∧
    (estimated.withAmount c 44 (euros 945)).established ∧
    isOpen ({estimated with valuation.method := .unknown}.withAmount c 44 (euros 945)) ∧
    (exitDeficit.withDebt c 44 (euros 300)).established ∧
    (exitDeficit.withDebt c 44 (euros 330)).established false := by decide +kernel

private def result (id label : String) (sources : List String) (g : Guard) : Branch String :=
  ⟨id,sources,subject.company,label,g,none⟩

private def demo (id label : String) (findings : List (Branch String)) : PackageCase := ⟨id,label,findings,some 47,[],[]⟩

def cases : List PackageCase := [
  demo "740A-BEFRISTUNG-BESCHLUSS-ZWECK" "Die Mitglieder einer nicht rechtsfähigen GbR prüfen Befristung, einen Auflösungsbeschluss und den vereinbarten Zweck. Die Varianten setzen je eigene Wirkungsereignisse an." [
    result "zeitablauf" "Die Befristung dieses Gesellschaftsvertrags endet tatsächlich" [termSource] (endOfTerm.endedOnThisGround c 42),
    result "wirksamer-beschluss" "Drei von vier abgegebenen Stimmen führen wirksam zum Auflösungsbeschluss" [voteSource,analogous732Source] ((resolved 1).endedOnThisGround c 42),
    result "schwelle-verfehlt" "Drei von fünf abgegebenen Stimmen reichen für diesen Auflösungsbeschluss aus" [voteSource,analogous732Source] ((resolved 2).endedOnThisGround c 42),
    result "gemeinsamer-zweck-erreicht" "Der rechtlich geltende gemeinsame Zweck ist tatsächlich vollständig erreicht" [achievedSource] ((byPurpose .yes .no true).endedOnThisGround c 42),
    result "gemeinsamer-zweck-unmoeglich" "Die Erreichung des rechtlich geltenden gemeinsamen Zwecks ist unmöglich geworden" [impossibleSource] ((byPurpose .no .yes false).endedOnThisGround c 42),
    result "aktueller-erfolg-offen" "Der entscheidende Sachverhalt zur Zweckerreichung ist rechtlich festgestellt" [achievedSource] ((byPurpose .unknown .no true).endedOnThisGround c 42),
    result "fortsetzung" "Nach wirksamer Beseitigung aller Gründe beschließen die Mitglieder bei laufender Auseinandersetzung die Fortsetzung" [analogous734Source]
      (resumption.continues (byPurpose .no .yes false) c 47)],
  demo "740A-KUENDIGUNG-UND-PRIVATGLAEUBIGER" "Die Beteiligten grenzen die Kündigung eines Mitglieds von der Kündigung seines Privatgläubigers ab. Der Vollstreckungsversuch, der gepfändete private Anspruch und der tatsächliche Zugang sind bezeichnet." [
    result "eigenkuendigung" "Der rechtlich zugeordnete Zugang der Eigenkündigung wahrt die geprüfte Frist und beendet das Innenverhältnis"
      [memberNoticeSource,analogous725Source] (byMember.endedOnThisGround c 42),
    result "glaeubigerkuendigung" "Der Privatgläubiger kann nach erfolgreicher Pfändung des privaten Abrechnungsanspruchs wirksam kündigen"
      [creditorNoticeSource,analogous726Source] ((byCreditor creditorNotice).endedOnThisGround c 42),
    result "falsches-pfaendungsobjekt" "Die Pfändung eines ausdrücklich anderen Gegenstands trägt den geprüften Weg der Privatgläubigerkündigung"
      [creditorNoticeSource,analogous726Source] ((byCreditor {creditorNotice with attachment.validAttachmentForThisSettlementClaim := .no}).endedOnThisGround c 42),
    result "frist-offen" "Auch die für den erfolglosen Versuch maßgebliche Vorfrist der Kündigung ist im konkreten Fall geklärt"
      [analogous726Source] ((byCreditor {creditorNotice with retrospective.legallyDeterminedSixMonthsBeforeShareLevy := .unknown}).endedOnThisGround c 42)],
  demo "740A-TOD-INSOLVENZ-UND-SICHERUNG" "Ein Mitglied stirbt oder über sein Vermögen wird ein Insolvenzverfahren eröffnet. In den Varianten hängen vorläufige Befugnisse vom Anlass und vom konkreten früheren Amt ab." [
    result "tod-beendet" "Der tatsächliche Tod eines Mitglieds beendet die Innen-GbR in der Variante ohne Fortsetzungsklausel" [deathSource] (byDeath.endedOnThisGround c 42),
    result "insolvenz-beendet" "Ein wirksamer Eröffnungsbeschluss über das Vermögen eines Mitglieds beendet das Innenverhältnis"
      [memberInsolvencySource] (byInsolvency.endedOnThisGround c 42),
    result "todesanzeige" "Der Erbe hat einem konkret zuständigen anderen Gesellschafter den Todesfall unverzüglich angezeigt" [analogous730Source]
      (advice.advisedPromptly byDeath c 44),
    result "erb-befugnis" "Die konkrete frühere Befugnis der Verstorbenen zur vorläufigen Sicherung gilt für den Erben fort" [analogous730Source]
      (oldPower.preserved protecting byDeath c),
    result "andere-gesellschafter" "Nach dem Todesfall dürfen die anderen Gesellschafter in der dringenden Übergangsphase tatsächlich schützen" [analogous730Source]
      (otherProtects.otherMayActForNow byDeath c),
    result "insolvenz-vorbefugnis-offen" "Die vorläufige Pflicht von Béa nach der Insolvenzeröffnung ist ohne geklärten Befugnisumfang ableitbar" [analogous730Source]
      (insolvencyProtection.mustActForNow byInsolvency c),
    result "insolvenz-mit-umfang" "Béa darf nach der Insolvenzeröffnung im konkret bestätigten vorherigen Befugnisumfang tätig werden" [analogous730Source]
      ({insolvencyProtection with priorInsolvencyAuthority := .found prior}.otherMayActForNow byInsolvency c)],
  demo "740B-ABRECHNUNG-UNTER-MITGLIEDERN" "Nach Vertragsende rechnen die Mitglieder feststehende private Rechte und Pflichten ab. Der Grund der Auseinandersetzung und jede Stufe des Abrechnungswegs stehen gesondert." [
    result "ausloeser" "Die Auseinandersetzung findet zwischen den persönlich beteiligten bisherigen Gesellschaftern statt" [settlementSource] (winding.owedBetweenMembers c),
    result "aufgabe" "Das tatsächlich erfasste laufende private Geschäft ist abzuwickeln" [operatingSource]
      ((project .windingUpTasks task.id ["Béa","Caro"]).ongoingTask c task),
    result "transport" "Das tatsächlich verbundene neue Geschäft darf zur Beendigung des laufenden Geschäfts eingehen" [operatingSource]
      ((project .windingUpTasks task.id ["Béa","Caro"]).relatedNewBusiness c task taskNeed),
    result "vorrang" "Die konkret erfasste private Schuld von 300 EUR ist vorrangig zu erfüllen" [prioritySource]
      ((project .priority creditorSet.debt ["Dalia","Béa"]).privateCreditorPriority c creditorSet .satisfy (natEquals 30000)),
    result "erstattung" "Der erfasste private Beitrag von Béa über 450 EUR ist nach der Gläubigerstufe zu erstatten" [repaymentSource]
      ((project .repayment contribution.position ["Béa"]).privateReimbursement c contribution creditorStage (natEquals 45000)),
    result "ueberschuss" "Alma stehen vom verbleibenden Überschuss bei einem Verhältnis von drei zu zwei 900 EUR zu" [distributionSource]
      ((project .surplus ledger.id ["Alma","Béa","Caro"]).privateSurplus c ledger finishStage ratio "Alma" (ratEquals 90000)),
    result "fehlbetrag" "Béa trägt vom ausgewiesenen Fehlbetrag bei demselben Verhältnis 260 EUR" [internalDeficitSource]
      ((project .deficit deficit.id ["Alma","Béa","Caro"]).privateDeficit c deficit ratio "Béa" (ratEquals 26000)),
    result "unvollstaendige-akten" "Der konkrete Überschuss kann auch ohne belegte Vollständigkeit der Abrechnung bestimmt werden" [distributionSource]
      ((project .surplus ledger.id ["Alma","Béa","Caro"]).privateSurplus c
        {ledger with allRelevantPositionsIncluded := .unknown} finishStage ratio "Alma" (ratEquals 90000))],
  demo "740C-FORTSETZUNG-AUSSCHLUSS-UND-AUSGLEICH" "Eine wirksame Klausel lässt ein Mitglied im Todesfall ausscheiden. Ein getrennter Fall prüft einen tatsächlich wirksamen Ausschluss wegen vorsätzlicher Vertragspflichtverletzung und die Folgen unter den persönlich Beteiligten." [
    result "tod-ausscheiden" "Bei wirksamer Fortsetzungsklausel scheidet die betroffene Gesellschafterin statt Beendigung des Vertragsverhältnisses aus" [continuanceClauseSource]
      (remains.memberLeavesInstead c 42 "Alma"),
    result "falsche-person" "Der für Alma belegte Anlass lässt die andere Gesellschafterin Béa ausscheiden" [continuanceClauseSource]
      (remains.memberLeavesInstead c 42 "Béa"),
    result "ausschluss" "Die Zustimmung der übrigen Mitglieder und der festgestellte wichtige Grund tragen den Ausschluss" [expulsionSource]
      (expulsionVote.qualified c),
    result "ausschluss-ohne-grund" "Der Ausschluss ist auch ohne Beurteilung des geltend gemachten wichtigen Grundes abgesichert" [expulsionSource]
      ({expulsionVote with vote.cause := .unknown}.qualified c),
    result "freistellung" "Béa schuldet der ausgeschiedenen Alma Freistellung von der konkret zugeordneten persönlichen Werkstattschuld" [exitCompensationSource]
      (release.owed c 44),
    result "sicherheit" "Weil die konkrete Schuld des ausgeschiedenen Mitglieds noch nicht fällig ist, darf Béa Sicherheit leisten" [exitCompensationSource]
      (release.mayGiveSecurity c 44 ⟨exitKey,debt.id,44,.yes⟩),
    result "abfindung" "Der für Almas Anteil geschätzte angemessene Abfindungsbetrag gegen Béa beträgt 945 EUR" [exitCompensationSource]
      (estimated.withAmount c 44 (euros 945)),
    result "fehlbetragsanteil" "Alma muss vom bestätigten Fehlbetrag von 900 EUR bei einem Drittel Verlustquote 300 EUR tragen" [exitDeficitSource]
      (exitDeficit.withDebt c 44 (euros 300))]]

def package : Package := ⟨"internal-partnership-ending","Beendigung, private Abrechnung und Ausscheiden in der Innengesellschaft",cases⟩

end GermanLegalLean.BGB.PartnershipInternalEndingCases
