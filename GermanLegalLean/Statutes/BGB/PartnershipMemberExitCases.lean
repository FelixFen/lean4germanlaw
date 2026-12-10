import GermanLegalLean.Statutes.BGB.PartnershipMemberExit
import GermanLegalLean.Statutes.BGB.PartnershipMembershipTerminationCases

namespace GermanLegalLean.BGB.PartnershipMemberExitCases

open PartnershipMemberExit
open PartnershipMembershipTermination
open PartnershipMembershipTerminationCases (ordinaryNotice privateCreditor materialDuty row)
open PartnershipMembershipTerminationCases.Fixtures
open PartnershipPartnerLiability (Matter)
open PartnershipChangesAndAssets (TerminalDeparture)
open PerformanceBreach (Occurrence)

def legalReview (basis : ExitCause) (endingAt : Tick) (dissolution : Evidence := .no) : Review :=
  let person := basis.membership.member
  ⟨basis,some ⟨basis.membership,basis.kind,basis.trigger.name,basis.trigger.atTime,
    "Anlassbezogene Prüfung des Gesellschaftsvertrags V15",dissolution⟩,member person endingAt,.yes⟩

def death : PartnerDeath := ⟨membership ada,ada,event "Belegter Tod von Ada" 180⟩
def deathExit := legalReview (.death death) 180
def terminated := legalReview (.byMember (.regular ordinaryNotice)) 350

def opened : PersonalInsolvency :=
  ⟨membership ada,"Insolvenzgericht 13 IN 27",.personalAssets ada,event "Wirksame persönliche Insolvenzeröffnung" 200,.yes⟩

def insolvencyExit := legalReview (.insolvency opened) 200
def creditorExit := legalReview (.byPrivateCreditor privateCreditor) 360

def expulsion : ExpulsionResolution :=
  ⟨⟨membership ada,"Ausschließungsbeschluss B17"⟩,event "Die anderen stimmen über Austritt B17 ab" 250,
    ⟨ref,250,[ada,bilal],.yes⟩,[bilal],.yes,.defaultUnanimity .yes,
    .impossiblePerformance (materialDuty ada ada 238) .yes,.yes⟩

def aliasedExpulsion : ExpulsionResolution :=
  let duty := {materialDuty ada ada 238 with breachOrImpossibility.name := expulsion.vote.name}
  {expulsion with cause := .impossiblePerformance duty .yes}

def notified : ExpulsionNotification :=
  ⟨expulsion.key,ada,event "Zugeordnete Mitteilung des Beschlusses an Ada" 285,.yes,.unknown⟩

def excluded := legalReview (.expulsion expulsion (some notified)) 285

def dissolved := legalReview (.death death) 180 .yes
def unexplainedTerms := legalReview (.death death) 180 .unknown

def contractual : ContractualCause :=
  ⟨membership ada,"Vertrag § 12: vereinbarter Verlust der Berufszulassung",
    event "Feststehender Verlust der mitgliedschaftsrechtlich erforderlichen Zulassung" 275,.yes,.yes⟩

def contractualExit := legalReview (.contractual contractual) 275

def terminal : TerminalDeparture :=
  ⟨ref,⟨ref,285,[ada,bilal],.yes⟩,notified.notifiedAt,
    [⟨ada,notified.notifiedAt,.yes⟩],.yes,.yes⟩

theorem actual_death_personal_insolvency_and_agreed_ground_are_separate :
    ((deathExit.endedAt matter).map (·.atTime) == some 180) = true ∧
      ((insolvencyExit.endedAt matter).map (·.atTime) == some 200) = true ∧
      ((contractualExit.endedAt matter).map (·.atTime) == some 275) = true ∧
      ((legalReview (.death {death with deadPerson := bilal}) 180).departs matter).established false = true ∧
      ((legalReview (.insolvency {opened with party := .partnershipAssets ref}) 200).departs matter).established false = true ∧
      openGuard ((legalReview (.contractual {contractual with thisEventFulfilsAgreedGround := .unknown}) 275).departs matter) = true := by decide +kernel

theorem the_same_statutory_ground_cannot_both_dissolve_and_remove_the_individual :
    (deathExit.departs matter).established = true ∧
      (deathExit.contractDissolutionDisplaces matter).established false = true ∧
      (dissolved.contractDissolutionDisplaces matter).established = true ∧
      (dissolved.departs matter).established false = true ∧
      openGuard (unexplainedTerms.departs matter) = true ∧
      openGuard (unexplainedTerms.contractDissolutionDisplaces matter) = true := by decide +kernel

theorem a_notice_can_be_valid_before_the_departure_occurs :
    (terminated.cause.basis (matter 265)).established = true ∧
      (terminated.endedAt (matter 265)).isNone = true ∧
      ((terminated.endedAt matter).map (·.atTime) == some 350) = true ∧
      (creditorExit.cause.basis (matter 315)).established = true ∧
      (creditorExit.endedAt (matter 315)).isNone = true ∧
      ((creditorExit.endedAt matter).map (·.atTime) == some 360) = true := by decide +kernel

theorem the_other_partner_can_resolve_exclusion_before_notification :
    (expulsion.singleOtherNoBarrier matter).established = true ∧
      (expulsion.qualified (matter 260)).established = true ∧
      (excluded.endedAt (matter 260)).isNone = true ∧
      ((excluded.endedAt matter).map (·.atTime) == some 285) = true ∧
      (excluded.terminalHandoff matter terminal bilal).established = true ∧
      (excluded.terminalHandoff matter terminal chen).established false = true ∧
      (expulsion.cause.statutoryExample expulsion.key.membership matter 250 true misconductSource).established = true ∧
      ({ expulsion with votedInFavour := [ada] }.qualified matter).established false = true ∧
      ((legalReview (.expulsion expulsion (some {notified with notified := bilal})) 285).departs matter).established false = true ∧
      (aliasedExpulsion.qualified matter).gaps.any (·.evidence == Evidence.disputed) = true ∧
      openGuard ((legalReview (.expulsion expulsion none) 285).departs matter) = true := by decide +kernel

theorem proven_majority_rule_is_bound_to_votes_of_actual_other_partners :
    let all : ExpulsionResolution := {expulsion with roster.people := [ada,bilal,chen]}
    let majority : ExpulsionResolution :=
      { all with basis := .agreedThreshold "Wirksame Stimmenmehrheit für diesen konkreten Ausschluss" .yes }
    (all.qualified matter).established false = true ∧
      (majority.qualified matter).established = true ∧
      ({ majority with votedInFavour := [bilal,ada] }.qualified matter).established false = true := by decide +kernel

def cases : List PackageCase := [
  row "DEATH-AT-CONFIRMED-TIME" "Die konkret beteiligte Gesellschafterin verstirbt. Eine den Fall erfassende vertragliche Auflösungsregel ist ausgeschlossen."
    (deathExit.findings matter),
  row "DEATH-CONTRACTUAL-DISSOLUTION" "Für genau diesen Todesfall besteht eine wirksame vertragliche Auflösungsklausel."
    (dissolved.findings matter),
  row "DEATH-AGREEMENT-UNKNOWN" "Der Tod ist belegt, die nach konkretem Vertrag maßgebliche Auflösungsfolge noch ungeklärt."
    (unexplainedTerms.findings matter),
  row "PERSONAL-INSOLVENCY" "Wirksame Eröffnung des Insolvenzverfahrens über das eigene Vermögen der Gesellschafterin."
    (insolvencyExit.findings matter),
  row "PARTNERSHIP-INSOLVENCY" "Das Gericht hat nur das Verfahren über das Vermögen der Gesellschaft eröffnet."
    ((legalReview (.insolvency {opened with party := .partnershipAssets ref}) 200).findings matter),
  row "CONTRACTUAL-ADDITIONAL-CAUSE" "Verlust einer in wirksamer Vertragsklausel bezeichneten Berufszulassung als zusätzlicher Ausscheidensgrund."
    (contractualExit.findings matter),
  row "ORDINARY-NOTICE-NOT-YET-DEPARTED" "Die wirksame Kündigung ist zugestellt. Beim Bewertungszeitpunkt ist ihr rechtliches Fristende noch nicht eingetreten."
    (terminated.findings (matter 265)) 265,
  row "ORDINARY-NOTICE-DEPARTED" "Für dieselbe Kündigung ist das beurteilte Kalenderjahresende jetzt eingetreten."
    (terminated.findings matter),
  row "PRIVATE-NOTICE-NOT-YET-DEPARTED" "Der legitimierte Privatgläubiger hat gekündigt. Die Kündigungsfrist läuft beim geprüften Zeitpunkt noch."
    (creditorExit.findings (matter 315)) 315,
  row "PRIVATE-NOTICE-DEPARTED" "Der rechtlich maßgebliche Jahresendpunkt der Privatgläubigerkündigung ist eingetreten."
    (creditorExit.findings matter),
  row "EXPULSION-RESOLUTION-AND-ACTUAL-NOTICE" "Die allein andere Gesellschafterin stimmt für den Beschluss wegen der wesentlichen unmöglich gewordenen Vertragspflicht. Später wird der Beschluss wirksam mitgeteilt."
    (expulsion.findings matter ++ excluded.findings matter),
  row "EXPULSION-BEFORE-ACTUAL-NOTICE" "Der wirksame Beschluss ist belegt. Die Mitteilung liegt nach dem Bewertungszeitpunkt."
    (expulsion.findings (matter 260) ++ excluded.findings (matter 260)) 260,
  row "EXPULSION-UNKNOWN-NOTICE" "Der wirksame Beschluss ist belegt. Für die Mitteilung an genau die betroffene Person fehlt der konkrete Beleg."
    ((legalReview (.expulsion expulsion none) 285).findings matter),
  row "EXPULSION-SELF-VOTE" "Die einzige positive Stimme im Verfahren stammt von der auszuscheidenden Person selbst."
    ({expulsion with votedInFavour := [ada]}.findings matter),
  row "EXPULSION-REPEATED-IDENTITY" "Die positive Pflichtverfehlung und die spätere Beschlussfassung tragen dieselbe Kennung für unterschiedliche Zeitpunkte."
    (aliasedExpulsion.findings matter),
  row "EXPULSION-AGREED-THRESHOLD" "Zwei andere Gesellschafter sind festgestellt. Die konkret beurteilte wirksame Mehrheitsklausel ist durch die belegte Stimme eines der beiden erfüllt."
    ({expulsion with roster.people := [ada,bilal,chen], basis :=
      .agreedThreshold "Anwendbare und erreichte besondere Mehrheit" .yes}.findings matter)]

def package : Package := ⟨"partnership-member-exit",
  "Ausscheidensgründe, Wirkungspunkte und Ausschließung aus wichtigem Grund",cases⟩

end GermanLegalLean.BGB.PartnershipMemberExitCases
