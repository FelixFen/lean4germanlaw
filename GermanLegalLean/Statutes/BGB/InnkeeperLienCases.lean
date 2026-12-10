import GermanLegalLean.Statutes.BGB.InnkeeperLien

namespace GermanLegalLean.BGB.InnkeeperLienCases

open InnkeeperLiability InnkeeperLien
open AvoidanceGrounds (Moment)

private def date (year : Int) (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal)
    (second : Fin 86400 := 0) : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip year month day,second⟩
private def point (name : String) (time : Moment) : DatedMark := ⟨⟨name,time.tick?.getD 0,.yes⟩,.found time⟩

def booking : StayRef := ⟨"Gastverhältnis Q2","Pension E7","Gastwirt Doro","Aufgenommener Gast Jan"⟩
def december := date 2026 12 1 49000
def s : Stay := ⟨booking,(point "Der Gast wird tatsächlich aufgenommen" (date 2026 10 7 43200)).event,
  .found (some (point "Tatsächlicher endgültiger Auszug" (date 2026 10 10 43200)).event),december.tick?.getD 0,.yes,.yes,.yes⟩
def item : Property := ⟨⟨booking,"Tatsächlich diesem Gast gehörender Koffer K19"⟩,.ordinary,.yes⟩
def brought : Bringing := ⟨item.ref,(point "Der Koffer wurde in das Gasthaus gebracht" (date 2026 10 7 47000)).event,
  .withinInn .yes,.unknown,.unknown,.yes⟩
def claim : SecuredClaim := ⟨booking,"Offene Unterkunft G8",booking.innkeeper,booking.guest,.accommodation,.yes⟩
def lien : Lien := ⟨s,item,brought,claim,.yes,.general .yes⟩
def ring : Property := ⟨⟨booking,"Unpfändbarer Trauring des Gastes"⟩,.precious,.yes⟩
def ringLien : Lien := {lien with property := ring,brought := {brought with ref := ring.ref},seizability := .weddingRing .yes}
def otherOwnership := {lien with belongedToGuestAtRelevantTime := .no}
def whenRemoved := date 2026 10 10 45200
def carriedAway : Removal := ⟨item.ref,claim.id,"Entfernung X4",(point "Angegebene konkrete Entfernung" whenRemoved).event,
  .yes,.unknown,.no,.no,.no,.no⟩
def ordinaryTaking := {carriedAway with usualInTheCircumstances := .yes,innkeeperKnewAtActualRemoval := .yes}
def enoughSecurityRetained := {carriedAway with remainingItemsObviouslySuffice := .yes}
def legalOpposition := {carriedAway with innkeeperKnewAtActualRemoval := .yes,validObjectionWasActuallyMadeBeforeRemoval := .yes}

def provision : Security := ⟨item.ref,claim.id,(point "Sicherheitsleistung erreicht tatsächlichen Pfandgläubiger" (date 2026 10 10 44000)).event,
  .yes,.yes,.found 60000,.found 40000⟩
def newSecurity := {provision with provided := (point "Spätere Sicherung dieses Anspruchs" (date 2026 10 11 43200)).event}
def notEnough := {provision with adequateForConcreteClaim := .no,effectiveProvidedCents := .found 12000}
def atEqualMark := {provision with provided := (point "Sicherungsleistung mit derselben groben Zeitmarke wie der Besitzvorgang" whenRemoved).event}
def noneGiven : SecurityReview := .noSecurity .yes

def knowledge := point "Gastwirt erfährt erstmals von der konkreten Entfernung" (date 2026 10 12 46700)
def noAction : RecoveryWindow := ⟨item.ref,carriedAway.id,knowledge,.yes,.unknown,.unadjusted .yes,.found none,.yes,december,.found whenRemoved⟩
def courtMade : CourtClaim := ⟨item.ref,carriedAway.id,claim.id,booking.innkeeper,"Gerichtliche Sache aus genau dieser Entfernung Z3",
  point "Letzter Tag für die tatsächliche gerichtliche Geltendmachung" (date 2026 11 12 59000),.yes,.unknown⟩
def withinMonth := {noAction with asserted := .found (some courtMade)}
def tooLate := {noAction with asserted := .found (some {courtMade with asserted := point "Gerichtliche Geltendmachung nach der Monatsgrenze" (date 2026 11 13 30000)})}
def possessionDemand : PossessionDemand := ⟨item.ref,carriedAway.id,claim.id,booking.innkeeper,"Tatsächlicher Besitzer des Koffers",
  (point "Gastwirt verlangt von dem tatsächlichen Besitzer Herausgabe zur Besitzüberlassung" (date 2026 10 14 34000)).event,.yes,.yes,.unknown,.unknown⟩
def beforeRemoval := {possessionDemand with assertedAt := (point "Erklärung liegt vor der konkreten späteren Entfernung" (date 2026 10 10 43700)).event}

def longStay := {s with admitted := (point "Aufnahme im schon länger dauernden Gastverhältnis" (date 2024 8 23 43000)).event}
def longLien := {lien with stay := longStay}
def levy : CreditorLevy := ⟨item.ref,"Anderer pfändender Gläubiger","Vollstreckungsakte O1",point "Die konkrete Sache wird für den anderen Gläubiger gepfändet" (date 2026 10 8 40000),.yes,.yes,.unknown⟩
def firstSlice : ClaimTimeSlice := ⟨claim.id,(date 2025 8 2).day,(date 2025 9 2).day,.yes,.yes⟩
def recentSlice := {firstSlice with fromDay := (date 2026 1 5).day,untilExclusive := (date 2026 2 5).day}
def spanningSlice := {firstSlice with untilExclusive := (date 2025 11 2).day}
def openState (g : Guard) : Bool := !(g.established || g.established false)

set_option maxRecDepth 27000
set_option maxHeartbeats 100000000

theorem arising_lien_and_item_attachment_are_specific_to_the_actual_guest_and_debt :
    lien.arose.established ∧
    ({lien with debt := {claim with kind := .otherNeeds .yes}}.arose).established ∧
    ({lien with debt := {claim with kind := .disbursement .yes}}.arose).established ∧
    ({lien with debt := {claim with kind := .unrelated}}.arose).established false ∧
    otherOwnership.arose.established false ∧ ringLien.arose.established false ∧
    ringLien.excludedByExemption.established ∧ lien.excludedByExemption.established false ∧
    openState ({ringLien with seizability := .weddingRing .unknown}.excludedByExemption) := by decide +kernel

theorem removal_objection_and_security_are_tested_for_the_particular_action :
    (ordinaryTaking.extinguishes lien).established ∧
    (ordinaryTaking.mayObject lien).established false ∧
    (enoughSecurityRetained.mayObject lien).established false ∧
    (carriedAway.preserves lien).established ∧
    (legalOpposition.preserves lien).established ∧
    (carriedAway.mayPreventWithoutCourt lien noneGiven).established ∧
    (carriedAway.mayTakePossessionOnDeparture lien noneGiven .yes .unknown).established ∧
    (provision.averts lien).established ∧ (provision.releasesItem lien).established ∧
    (notEnough.releasesItem lien).established false ∧
    (carriedAway.mayPreventWithoutCourt lien (.given provision .unknown)).established false ∧
    (carriedAway.mayPreventWithoutCourt lien (.given newSecurity .unknown)).established ∧
    openState (carriedAway.mayPreventWithoutCourt lien (.given atEqualMark .unknown)) := by decide +kernel

theorem one_month_runs_from_specific_knowledge_and_only_the_correct_court_assertion_preserves :
    (noAction.lapsed carriedAway lien).established ∧
    (tooLate.lapsed carriedAway lien).established ∧
    (withinMonth.preservedByCourt carriedAway lien).established ∧
    (withinMonth.lapsed carriedAway lien).established false ∧
    (withinMonth.mayRecover carriedAway lien noneGiven).established ∧
    (withinMonth.mayDemandPossession carriedAway lien noneGiven possessionDemand).established ∧
    (withinMonth.mayDemandPossession carriedAway lien noneGiven beforeRemoval).established false ∧
    openState ({noAction with allClaimsWithinWindowReviewed := .no}.lapsed carriedAway lien) := by decide +kernel

theorem older_period_bar_relates_only_to_the_correct_creditor_and_seized_item :
    (levy.blocksThisEarlierPart longLien firstSlice).established ∧
    (levy.blocksThisEarlierPart longLien recentSlice).established false ∧
    openState (levy.blocksThisEarlierPart longLien spanningSlice) ∧
    ({levy with otherCreditor := booking.innkeeper}.blocksThisEarlierPart longLien firstSlice).established false ∧
    longLien.arose.established := by decide +kernel

private def result (id label : String) (sources : List String) (g : Guard) : Branch String := ⟨id,sources,booking.booking,label,g,none⟩
private def demo (id desc : String) (findings : List (Branch String)) : PackageCase := ⟨id,desc,findings,some s.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "704-WELCHE-SACHE-UND-FORDERUNG" "Dem Gast tatsächlich gehörende Gegenstände, verschiedene Forderungen aus demselben Aufenthalt und konkrete Unpfändbarkeit werden unabhängig geprüft." [
    result "offene-unterkunft" "Die offene Unterkunftsforderung trägt den gesetzlichen Pfandanspruch am konkret eingebrachten Eigentum" [lienSource] lien.arose,
    result "auslage" "Eine konkret zugeordnete tatsächliche Auslage für die erfasste erbrachte Leistung ist gesichert" [lienSource]
      ({lien with debt := {claim with kind := .disbursement .yes}}.arose),
    result "unpfändbarer-ring" "Der eingebrachte Trauring ist unpfändbar und bleibt von diesem Gastwirtpfandrecht ausgenommen"
      [seizureSource] ringLien.excludedByExemption,
    result "noch-ungeklärter-ring" "Die Ausnahme greift für diesen Ring" [seizureSource]
      ({ringLien with seizability := .weddingRing .unknown}.excludedByExemption)],
  demo "704-ENTFERNUNG-WIDERSPRUCH-SICHERHEIT" "Der Gast zieht tatsächlich aus. Entfernungsbefugnis, bekannte oder unbekannte Entfernung und wirksame Sicherheit werden zu den jeweiligen Ereignissen geprüft." [
    result "unbekannt-entfernt" "Tatsächliche Entfernung ohne Wissen des Gastwirts lässt das Pfandrecht vorläufig bestehen" [removalSource] (carriedAway.preserves lien),
    result "gewöhnlich" "Eine gewöhnliche Entfernung darf auch bei vorhandener Pfandbindung nicht beanstandet werden" [objectionSource]
      (Guard.deny (ordinaryTaking.mayObject lien)),
    result "frühere-massnahme" "Eine später wirksam geleistete Sicherheit sperrt die frühere zulässige Verhinderung der Entfernung nicht" [stopSource]
      (carriedAway.mayPreventWithoutCourt lien (.given newSecurity .unknown)),
    result "endgültiger-auszug" "Bei endgültigem Auszug greift die gesetzlich zugeordnete Besitznahmebefugnis" [possessSource]
      (carriedAway.mayTakePossessionOnDeparture lien noneGiven .yes .unknown),
    result "sicherheit-gegen-ausübung" "Wirklich gedeckte Sicherheit wendet die Geltendmachung ab" [adequateSecuritySource] (provision.averts lien),
    result "freigabe-des-einzelstücks" "In Höhe des wirklich bewerteten Koffers wirksam gestellte Sicherheit befreit gerade diesen Gegenstand" [releaseItemSource]
      (provision.releasesItem lien)],
  demo "704-RÜCKHOLEN-UND-MONATSFRIST" "Die Sache wurde ohne Wissen des Gastwirts entfernt. Die konkret maßgebliche Kenntnis tritt am 12. Oktober ein. Gerichtliche Geltendmachung am 12. oder 13. November führt zu verschiedenen Ergebnissen." [
    result "herausgabeposition" "Gerichtlich rechtzeitig behauptete Verpflichtung zur Herausgabe dieser Sache kann ausgeübt werden" [recoverSource]
      (withinMonth.mayRecover carriedAway lien noneGiven),
    result "besitzanspruch" "Nach dem tatsächlichen Auszug betrifft das ausdrücklich geprüfte Verlangen die Überlassung des Besitzes" [recoverSource]
      (withinMonth.mayDemandPossession carriedAway lien noneGiven possessionDemand),
    result "zu-spät" "Gerichtlich erst nach der maßgeblichen Monatsgrenze geltend gemachter Anspruch erhält das Pfandrecht nicht" [lapseSource]
      (tooLate.lapsed carriedAway lien),
    result "noch-rechtzeitig" "Konkrete gerichtliche Geltendmachung wahrt die Monatsfrist" [lapseSource] (withinMonth.preservedByCourt carriedAway lien)],
  demo "704-RELATIVER-VORRANG-DRITTPFÄNDUNG" "Bei einem längeren Aufenthalt pfändet ein konkret anderer Vollstreckungsgläubiger den Koffer. Alter und neuer Beherbergungsabschnitt werden einzeln zugeordnet." [
    result "älterer-teil" "Für den vor dem letzten Jahr liegenden konkret nachgewiesenen Teil ist die Geltendmachung gegenüber genau diesem Gläubiger ausgeschlossen" [otherCreditorSource]
      (levy.blocksThisEarlierPart longLien firstSlice),
    result "neuerer-teil" "Auch der jüngere Teil derselben Forderung unterliegt dieser relativen zeitlichen Grenze" [otherCreditorSource]
      (levy.blocksThisEarlierPart longLien recentSlice),
    result "teil-über-grenze" "Die gesamte über die Jahresgrenze reichende Position ist rechtlich einheitlich eingeordnet" [otherCreditorSource]
      (levy.blocksThisEarlierPart longLien spanningSlice)]]

def package : Package := ⟨"innkeeper-lien","Gastwirtpfandrecht, Entfernung, Sicherheit und Drittpfändung nach § 704 BGB",cases⟩

end GermanLegalLean.BGB.InnkeeperLienCases
