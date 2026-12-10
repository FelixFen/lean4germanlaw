import GermanLegalLean.Statutes.BGB.PartnershipMembershipTermination

namespace GermanLegalLean.BGB.PartnershipMembershipTerminationCases

open PartnershipMembershipTermination
open PartnershipFormationAndSeat (Ref Formation Company PublicParticipation)
open PartnershipPartnerLiability (Matter MemberAt)
open PerformanceBreach (Occurrence)
open MortgageEstablishmentAndScope (Money)

namespace Fixtures

def event (label : String) (when : Tick) : Occurrence := ⟨label, when, .yes⟩
def ada := "Ada Fink"
def bilal := "Bilal Frank"
def chen := "Chen Liu"
def creditor := "Privatgläubigerin Dinah Koch"
def ref : Ref := ⟨"GbR Werkraum Elbhang", "Gesellschaftsvertrag V15"⟩

def formation : Formation :=
  ⟨ref,event "Vertrag zur Werkstatt" 50,[ada,bilal],
    "Gemeinsamer Betrieb einer Reparaturwerkstatt",900,.yes,.yes,.yes⟩

def company : Company :=
  ⟨formation,.found (some ⟨ref,event "Bildung des gemeinsamen Verkehrswillens" 65,
    .yes,.yes,.yes,.no,.unknown⟩),.found none⟩

def participation : PublicParticipation :=
  ⟨ref,event "Erster Auftritt der Werkstatt" 76,⟨ref,76,[ada,bilal],.yes⟩,.yes,.yes,.unknown⟩

def matter (asOf : Tick := 650) : Matter :=
  {company := {company with formation.asOf := asOf}, participation := .found (some participation)}

def membership (who : String) : MemberKey := ⟨ref,who,"Mitgliedschaft nach V15 · " ++ who⟩

def member (who : String) (when : Tick) (proved : Evidence := .yes) : MemberAt := ⟨ref,who,when,proved⟩

def notice (who writer label : String) (issued received : Tick) : Notice :=
  ⟨⟨membership who,writer,ref.company,label⟩,event (label ++ " · Abgabe") issued,
   event (label ++ " · Zugang") received,.separatelyEstablished label ref.company received .yes,.yes,.unknown⟩

def openGuard (g : Guard) : Bool := !g.established && !g.established false

end Fixtures

open Fixtures

def ordinaryNotice : OrdinaryNotice :=
  let n := notice ada ada "Ordentliche Kündigung O1" 215 220
  ⟨n,member ada 220,.yes,.statutoryAfterReview .yes,
    some ⟨n.key,260,event "Rechtlich bestimmter Kalenderjahresabschluss" 350,.yes⟩⟩

def modifiedPurpose : OrdinaryNotice :=
  { ordinaryNotice with
    terms := .distinctPurpose ordinaryNotice.notice.key "Saison der gemeinsamen Werkstatt"
      (event "Wirksam zweckbedingter Austrittstermin" 300) .yes }

def modifiedContract : OrdinaryNotice :=
  { modifiedPurpose with
    terms := .distinctContract modifiedPurpose.notice.key "Wirksame Kündigungsregel § 16 Vertrag V15"
      (event "Wirksam vertraglich bestimmter Austrittstermin" 315) .yes }

def materialDuty (affected obliged : String) (when : Tick) : MaterialDutyCase :=
  ⟨membership affected,obliged,"Wesentliche gesellschaftsvertragliche Aufsichtspflicht",
    event "Nachgewiesener Pflichtvorgang P1" when,.yes,.yes,member obliged when⟩

def fixedNotice : FixedNotice :=
  let n := notice ada ada "Kündigung wegen Pflichtverletzung P1" 210 225
  ⟨n,member ada 225,570,.yes,.intentionalBreach (materialDuty ada bilal 200) .yes,none,.unknown⟩

def aliasedFixedNotice : FixedNotice :=
  let duty := {materialDuty ada bilal 200 with breachOrImpossibility.name := fixedNotice.notice.received.name}
  {fixedNotice with reason := .intentionalBreach duty .yes}

def fixedOtherGround : FixedNotice :=
  { fixedNotice with
    reason := .other fixedNotice.notice.key.member bilal "Festgestellte anderweitige nachhaltige Störung"
      (event "Beginn der konkreten Störung" 183) .yes
    legallyDeterminedEndForOtherGround := some (event "Gesondert geprüfter Kündigungsendpunkt" 275)
    legallyDeterminedEffectOfOtherGround := .yes }

def majorityNotice : AgeNotice :=
  let n := notice ada ada "Kündigung nach Volljährigkeit M1" 215 242
  let knowledge := event "Kenntnis der eigenen Mitgliedschaft" 203
  ⟨n,member ada 242,event "Rechtlich ermittelte Vollendung des 18. Lebensjahres" 190,.yes,
    none,.yes,.no,.actual knowledge .yes,some ⟨n.key.member,knowledge.name,203,290,.yes⟩,
    some n.received,.yes,.unknown⟩

def beforeMajority : AgeNotice :=
  {majorityNotice with notice.issued.atTime := 189}

def authorization : EnterpriseAuthorization :=
  ⟨membership ada,ada,"Familiengerichtlich genehmigte selbständige Reparaturwerkstatt",.yes,.yes⟩

def awkwardNotice : InopportuneNotice :=
  ⟨ordinaryNotice.notice,ordinaryNotice.member,.yes,.no⟩

def causedDamage : NoticeDamage :=
  ⟨ordinaryNotice.notice.key,ref,event "Konkret verursachter Ausfall" 320,
    some ⟨16000,"EUR-Cent"⟩,.yes,.yes⟩

def invalidTerm (path : ProtectedTermination) : ExcludingClause :=
  ⟨membership ada,"Unzulässige Sperrbestimmung V15 § 18",path,.yes⟩

def privateCreditor : CreditorNotice :=
  let n := notice ada creditor "Kündigung der Privatgläubigerin R2" 259 270
  let loan : PrivateClaimKey := ⟨ada,creditor,"Persönliches Darlehen R2"⟩
  let obtained := event "Nicht nur vorläufig vollstreckbarer Darlehenstitel" 150
  let failure := event "Erfolgloser Versuch in bewegliches Privatvermögen" 172
  let levy := event "Wirksame Pfändung dieses Gesellschaftsanteils" 223
  ⟨n,loan,member ada 270,⟨loan,"Urkundentitel R2",obtained,.yes⟩,
    ⟨loan,failure,.yes,.yes⟩,⟨membership ada,loan,levy,.yes⟩,
    ⟨loan,failure.name,levy.name,160,.yes⟩,⟨n.key,300,event "Kalenderjahresschluss R2" 360,.yes⟩,.yes⟩

def aliasMovablesAndDeclaration : CreditorNotice :=
  {privateCreditor with notice.issued.name := privateCreditor.tried.act.name}

theorem ordinary_calendar_and_exact_alternative_terms_have_different_ends :
    (ordinaryNotice.statutoryRoute matter).established = true ∧
      (ordinaryNotice.effectiveEnd matter).isSome = true ∧
      ((ordinaryNotice.effectiveEnd matter).map (·.atTime) == some 350) = true ∧
      (modifiedPurpose.modifiedRoute matter).established = true ∧
      ((modifiedContract.effectiveEnd matter).map (·.atTime) == some 315) = true ∧
      (modifiedPurpose.statutoryRoute matter).established false = true ∧
      ({ ordinaryNotice with indefiniteDuration := .no }.statutoryRoute matter).established false = true ∧
      openGuard ({ ordinaryNotice with terms := .statutoryAfterReview .no }.modifiedRoute matter) = true ∧
      ({ ordinaryNotice with terms := .statutoryAfterReview .no }.effectiveEnd matter).isNone = true ∧
      openGuard ({ ordinaryNotice with terms := .unknown }.statutoryRoute matter) = true := by decide +kernel

theorem only_the_proved_statutory_examples_carry_the_immediate_route_here :
    (fixedNotice.canTerminateEarly matter).established = true ∧
      (fixedNotice.immediate matter).established = true ∧
      ((fixedNotice.earlierEnd matter).map (·.atTime) == some 225) = true ∧
      ({ fixedNotice with effectiveFixedDuration := .no }.immediate matter).established = true ∧
      ({ fixedNotice with reason := .grosslyNegligentBreach (materialDuty ada bilal 200) .yes }.immediate matter).established = true ∧
      ({ fixedNotice with reason := .impossiblePerformance (materialDuty ada bilal 201) .yes }.immediate matter).established = true ∧
      ({ fixedNotice with reason := .intentionalBreach (materialDuty ada ada 200) .yes }.immediate matter).established false = true ∧
      (aliasedFixedNotice.immediate matter).gaps.any (·.evidence == Evidence.disputed) = true ∧
      (fixedOtherGround.canTerminateEarly matter).established = true ∧
      (fixedOtherGround.immediate matter).established false = true ∧
      ((fixedOtherGround.earlierEnd matter).map (·.atTime) == some 275) = true := by decide +kernel

theorem majority_route_distinguishes_the_bars_and_proved_knowledge :
    (majorityNotice.allowed matter).established = true ∧
      (beforeMajority.allowed matter).established false = true ∧
      openGuard ({ majorityNotice with notice.issued.atTime := 190 }.allowed matter) = true ∧
      ({ majorityNotice with notice.issued.atTime := 190, alreadyOfAgeAtIssuanceAtSharedMarker := .yes }.allowed matter).established = true ∧
      ({ majorityNotice with enterprise := some authorization, noApplicableAuthorizationAfterReview := .unknown }.allowed matter).established false = true ∧
      ({ majorityNotice with enterprise := some authorization }.allowed matter).gaps.any (·.evidence == Evidence.disputed) = true ∧
      ({ majorityNotice with enterprise := some {authorization with includesExactObjectOfSociety := .no} }.allowed matter).established = true ∧
      ({ majorityNotice with purposeOnlyPersonalNeeds := .yes }.allowed matter).established false = true ∧
      ({ majorityNotice with knowledge := .constructivelyAttributed (event "Kenntnis der eigenen Mitgliedschaft" 203) .yes }.timely matter).established = true ∧
      openGuard ({ majorityNotice with knowledge := .unknown }.allowed matter) = true := by decide +kernel

theorem improper_timing_causes_liability_without_erasing_the_ordinary_end :
    (awkwardNotice.improper matter).established = true ∧
      (causedDamage.recoverable awkwardNotice matter).established = true ∧
      (causedDamage.amount awkwardNotice matter == some ⟨16000,"EUR-Cent"⟩) = true ∧
      (ordinaryNotice.effectiveEnd matter).isSome = true ∧
      ({ awkwardNotice with importantGroundForThisSpecificMoment := .yes }.improper matter).established false = true ∧
      ((invalidTerm .importantGround).ineffective (membership ada) matter).established = true ∧
      ((invalidTerm .afterAdulthood).ineffective (membership ada) matter).established = true ∧
      openGuard ((invalidTerm .afterAdulthood).ineffective (membership bilal) matter) = false := by decide +kernel

theorem actual_levy_private_debt_and_legally_dated_unsuccessful_attempt_are_separate :
    (privateCreditor.canGiveNotice matter).established = true ∧
      ((privateCreditor.ending matter).map (·.atTime) == some 360) = true ∧
      ({ privateCreditor with independentPersonalDebtOfPartner := .no }.canGiveNotice matter).established false = true ∧
      ({ privateCreditor with title.enforceableInMoreThanAProvisionalCapacity := .no }.canGiveNotice matter).established false = true ∧
      ({ privateCreditor with tried.claim.debtor := bilal }.canGiveNotice matter).established false = true ∧
      ({ privateCreditor with retrospective.firstIncluded := 198 }.canGiveNotice matter).established false = true ∧
      (aliasMovablesAndDeclaration.canGiveNotice matter).gaps.any (·.evidence == Evidence.disputed) = true ∧
      openGuard ({ privateCreditor with attachment.legallyPledgedThisSpecificPartnershipShare := .unknown }.canGiveNotice matter) = true := by decide +kernel

def row (id description : String) (findings : List (Branch String)) (atTime : Tick := 650) : PackageCase :=
  ⟨"GBREXIT-" ++ id,description,findings,some atTime,(findings.flatMap (·.guard.premises)).eraseDups,
   ["Zeitmarken sind fest geordnet. Rechtliche Altersdaten, Fristenden und zusätzliche tatsächliche oder rechtliche Beurteilungen stehen als zugeordnete Eingaben in der Akte."]⟩

def cases : List PackageCase := [
  row "CALENDAR" "Die unbefristete Werkstattgesellschaft erhält die Kündigung innerhalb des rechtlich ermittelten Zeitfensters zum Jahresende."
    (ordinaryNotice.findings matter),
  row "SPECIFIC-TERMS" "Ein eigenständig belegter vertraglicher Endpunkt und ein gesonderter zweckgebundener Endpunkt werden je als Alternative geprüft."
    (modifiedPurpose.findings matter ++ modifiedContract.findings matter),
  row "OPEN-TERMS" "Für dieselbe Erklärung ist die Prüfung abweichender Vorgaben aus Vertrag oder Zweck noch offen."
    ({ordinaryNotice with terms := .unknown}.findings matter),
  row "UNSPECIFIED-DEVIATION" "Eine abweichende Vorgabe ist im Grundsatz festgestellt. Inhalt, Reichweite und der für die konkret erklärte Kündigung geltende Endpunkt sind noch offen."
    ({ordinaryNotice with terms := .statutoryAfterReview .no}.findings matter),
  row "FIXED-BREACH" "Die andere Gesellschafterin hat eine konkret bestätigte wesentliche Pflicht vorsätzlich verletzt. Es besteht ein wirksam befristeter Vertrag."
    (fixedNotice.findings matter),
  row "IMMEDIATE-ALSO-WITHOUT-FIXED-TERM" "Beim gesetzlich bezeichneten wichtigen Grund steht fest, dass keine wirksame feste Gesellschaftsdauer vereinbart ist."
    ({fixedNotice with effectiveFixedDuration := .no}.findings matter),
  row "FIXED-OTHER" "Ein gesondert bestätigter wichtiger Grund erlaubt die Kündigung bei fester Dauer. Der andere Endzeitpunkt wird eigenständig bestimmt."
    (fixedOtherGround.findings matter),
  row "FIXED-OWN-DEFAULT" "Der behauptete Beispielgrund des § 725 Abs. 2 S. 2 betrifft die eigene Pflicht des kündigenden Gesellschafters."
    ({fixedNotice with reason := .intentionalBreach (materialDuty ada ada 200) .yes}.findings matter),
  row "FIXED-REPEATED-IDENTITY" "Eine Pflichtverletzung und der spätere Zugang der Kündigung sind unter derselben Kennung erfasst."
    (aliasedFixedNotice.findings matter),
  row "MAJORITY" "Volljährigkeit, Kennen der konkreten Mitgliedschaft und das rechtlich ermittelte Dreimonatsfenster sind festgestellt."
    (majorityNotice.findings matter),
  row "MAJORITY-DECLARATION-ISSUED-TOO-EARLY" "Die Gesellschafterin gab die konkret vorgesehene Erklärung vor der Volljährigkeit ab. Der erst danach eingetretene Zugang steht eigens fest."
    (beforeMajority.findings matter),
  row "SAME-ENTERPRISE" "Eine rechtlich wirksame §-112-Ermächtigung betrifft genau den Gegenstand der Gesellschaft."
    ({majorityNotice with enterprise := some authorization,noApplicableAuthorizationAfterReview := .unknown}.findings matter),
  row "ENTERPRISE-AUTHORITY-DISPUTED" "Für dieselbe Mitgliedschaft und dasselbe Unternehmen sind zugleich eine konkrete wirksame Ermächtigung und ihr Ausschluss erfasst."
    ({majorityNotice with enterprise := some authorization}.findings matter),
  row "OTHER-ENTERPRISE" "Die bestätigte Ermächtigung erfasst den Gegenstand dieser Gesellschaft ausdrücklich nicht."
    ({majorityNotice with enterprise := some {authorization with includesExactObjectOfSociety := .no} }.findings matter),
  row "PERSONAL-PURPOSE" "Der konkrete Gesellschaftszweck dient ausschließlich den persönlichen Bedürfnissen der Gesellschafterin."
    ({majorityNotice with purposeOnlyPersonalNeeds := .yes}.findings matter),
  row "UNKNOWN-KNOWLEDGE" "Die Mitgliedschaft und die Volljährigkeit sind festgestellt. Das Datum rechtserheblicher Kenntnis oder rechtlich zugerechneten Wissens ist offen."
    ({majorityNotice with knowledge := .unknown}.findings matter),
  row "UNSEASONABLE-NOTICE-AND-LOSS" "Kündigung zur Unzeit ohne rechtfertigenden Grund. Eine konkret dadurch entstandene Schadensposition ist mit 160 Euro bestimmt."
    (ordinaryNotice.findings matter ++ [awkwardNotice.finding matter,causedDamage.finding awkwardNotice matter]),
  row "IMPORTANT-AT-THIS-TIME" "Für den an sich unzeitigen Zugang ist ein wichtiger Grund gerade zu diesem Zeitpunkt belegt."
    [{awkwardNotice with importantGroundForThisSpecificMoment := .yes}.finding matter],
  row "PROTECTED-RIGHTS" "Vertragliche Klauseln sperren im konkreten Fall die Kündigung aus wichtigem Grund oder nach Volljährigkeit."
    [(invalidTerm .importantGround).finding (membership ada) matter,(invalidTerm .afterAdulthood).finding (membership ada) matter],
  row "PRIVATE-CREDITOR" "Eine Privatgläubigerin hat den konkreten Anteil gepfändet, nachdem ein Versuch in bewegliches Vermögen innerhalb des rechtlich bestimmten Sechsmonatsfensters erfolglos blieb."
    [privateCreditor.finding matter],
  row "PROVISIONAL-PRIVATE-TITLE" "Der Titel der Privatgläubigerin ist nur vorläufig vollstreckbar."
    [{privateCreditor with title.enforceableInMoreThanAProvisionalCapacity := .no}.finding matter],
  row "PRIVATE-LEVY-AND-NOTICE-ALIAS" "Die Abgabe der Kündigung und der frühere konkrete erfolglose Vollstreckungsversuch sind beide unter derselben Ereigniskennung erfasst."
    [aliasMovablesAndDeclaration.finding matter],
  row "UNKNOWN-SHARE-LEVY" "Die Zuordnung der wirksamen Pfändung gerade dieses Gesellschaftsanteils ist noch offen."
    [{privateCreditor with attachment.legallyPledgedThisSpecificPartnershipShare := .unknown}.finding matter],
  row "OUTSIDE-SIX-MONTHS" "Der konkret bestätigte Versuch beweglicher Vollstreckung liegt vor der einschlägigen Sechsmonatsgrenze."
    [{privateCreditor with retrospective.firstIncluded := 198}.finding matter]]

def package : Package := ⟨"partnership-membership-termination",
  "Kündigung der Mitgliedschaft durch Gesellschafter oder Privatgläubiger",cases⟩

end GermanLegalLean.BGB.PartnershipMembershipTerminationCases
