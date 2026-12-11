import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.ElectionOffences

open BGB (Branch Package PackageCase)
open Mitigation (Range discretionary)

-- § 105
abbrev s105n1 := "stgb.105.1.1.1.legislative-body"
abbrev s105n2 := "stgb.105.1.1.2.federal-assembly"
abbrev s105n3 := "stgb.105.1.1.3.government-or-constitutional-court"
abbrev s105t := "stgb.105.1.1.coercion-of-constitutional-organs"
abbrev s105a2 := "stgb.105.2.1.less-serious-cases"
-- § 106
abbrev s106n1 := "stgb.106.1.1.1.federal-president"
abbrev s106n2 := "stgb.106.1.1.2.member-of-organ"
abbrev s106n2a := "stgb.106.1.1.2.a.member-of-legislative-body"
abbrev s106n2b := "stgb.106.1.1.2.b.member-of-federal-assembly"
abbrev s106n2c := "stgb.106.1.1.2.c.member-of-government-or-court"
abbrev s106t := "stgb.106.1.1.coercion-of-members"
abbrev s106a2 := "stgb.106.2.1.attempt-punishable"
abbrev s106a3 := "stgb.106.3.1.especially-serious-cases"
-- § 107
abbrev s107t := "stgb.107.1.1.obstructing-an-election"
abbrev s107sev := "stgb.107.1.1.especially-serious-cases"
abbrev s107a2 := "stgb.107.2.1.attempt-punishable"
-- § 107a
abbrev s107aa1 := "stgb.107a.1.1.electoral-fraud"
abbrev s107aa1s2 := "stgb.107a.1.2.unauthorised-vote-by-assistance"
abbrev s107aa2 := "stgb.107a.2.1.false-announcement-of-result"
abbrev s107aa3 := "stgb.107a.3.1.attempt-punishable"
-- § 107b
abbrev s107bn1 := "stgb.107b.1.1.1.entry-by-false-statements"
abbrev s107bn2 := "stgb.107b.1.1.2.entering-an-ineligible-person"
abbrev s107bn3 := "stgb.107b.1.1.3.preventing-an-entry"
abbrev s107bn4 := "stgb.107b.1.1.4.standing-without-eligibility"
abbrev s107bt := "stgb.107b.1.1.forgery-of-electoral-documents"
abbrev s107ba2 := "stgb.107b.2.1.social-insurance-elections"
-- § 107c
abbrev s107c := "stgb.107c.1.violation-of-ballot-secrecy"
-- § 108
abbrev s108t := "stgb.108.1.1.coercion-of-voters"
abbrev s108sev := "stgb.108.1.1.especially-serious-cases"
abbrev s108a2 := "stgb.108.2.1.attempt-punishable"
-- § 108a
abbrev s108aa1 := "stgb.108a.1.1.deception-of-voters"
abbrev s108aa2 := "stgb.108a.2.1.attempt-punishable"
-- § 108b
abbrev s108ba1 := "stgb.108b.1.1.giving-voter-bribes"
abbrev s108ba2 := "stgb.108b.2.1.taking-voter-bribes"
-- §§ 108c, 108d
abbrev s108c := "stgb.108c.1.disqualification-from-voting-rights"
abbrev s108d1 := "stgb.108d.1.elections-and-votes-covered"
abbrev s108d2 := "stgb.108d.2.signing-equals-voting"
-- § 108e
abbrev s108ea1 := "stgb.108e.1.1.taking-by-mandate-holders"
abbrev s108ea1l := "stgb.108e.1.1.less-serious-cases"
abbrev s108ea2 := "stgb.108e.2.1.giving-to-mandate-holders"
abbrev s108ea3 := "stgb.108e.3.1.equal-members"
abbrev s108ea3n1 := "stgb.108e.3.1.1.municipal-representative-body"
abbrev s108ea3n2 := "stgb.108e.3.1.2.directly-elected-regional-body"
abbrev s108ea3n3 := "stgb.108e.3.1.3.federal-assembly"
abbrev s108ea3n4 := "stgb.108e.3.1.4.european-parliament"
abbrev s108ea3n5 := "stgb.108e.3.1.5.international-parliamentary-assembly"
abbrev s108ea3n6 := "stgb.108e.3.1.6.foreign-legislative-body"
abbrev s108ea4s1 := "stgb.108e.4.1.conformity-with-status-rules"
abbrev s108ea4s2 := "stgb.108e.4.2.no-unjustified-advantage"
abbrev s108ea4n1 := "stgb.108e.4.2.1.political-office"
abbrev s108ea4n2 := "stgb.108e.4.2.2.lawful-party-donation"
abbrev s108ea5 := "stgb.108e.5.1.disqualification-from-voting-rights"

/-- Mindeststrafe in Jahren. -/
def atLeast (years : Nat) : Range := { minMonths := years * 12 }
/-- Freiheitsstrafe von … bis … Monaten. -/
def span (lo hi : Nat) : Range := { minMonths := lo, maxMonths := hi }
/-- Freiheitsstrafe bis zu … Monaten oder Geldstrafe. -/
def upTo (months : Nat) : Range := { maxMonths := months, fineMaxRates := some 360 }
/-- Freiheitsstrafe bis zu sechs Monaten oder Geldstrafe bis zu 180 Tagessätzen. -/
def minorRange : Range := { maxMonths := 6, fineMaxRates := some 180 }

structure Act where
  actor : String
  intent : Evidence := .yes
  attempted : Evidence := .no
  lessSevere : Evidence := .no
  severeCase : Evidence := .no
  -- Nötigungsmittel
  unlawful : Evidence := .no
  violence : Evidence := .no
  threatViolence : Evidence := .no
  evilThreat : Evidence := .no
  compelsPowers : Evidence := .no
  -- § 105
  legislature : Evidence := .no
  federalAssembly : Evidence := .no
  govOrCourt : Evidence := .no
  -- § 106
  president : Evidence := .no
  memberLegislature : Evidence := .no
  memberAssembly : Evidence := .no
  memberGovCourt : Evidence := .no
  -- § 108d
  parliamentElection : Evidence := .no
  euElection : Evidence := .no
  otherVote : Evidence := .no
  subnationalVote : Evidence := .no
  socialInsuranceElection : Evidence := .no
  signing : Evidence := .no
  -- § 107
  blocksElection : Evidence := .no
  -- § 107a
  votesUnauthorised : Evidence := .no
  assistantVote : Evidence := .no
  contraryToChoice : Evidence := .no
  noChoiceExpressed : Evidence := .no
  wrongResult : Evidence := .no
  falsifies : Evidence := .no
  announcesWrong : Evidence := .no
  -- § 107b
  falseStatements : Evidence := .no
  listEntry : Evidence := .no
  socialDocs : Evidence := .no
  entersOther : Evidence := .no
  knowsNoClaim : Evidence := .no
  preventsEntry : Evidence := .no
  knowsEligible : Evidence := .no
  standsAsCandidate : Evidence := .no
  notEligible : Evidence := .no
  heavierProvision : Evidence := .no
  -- § 107c
  breachesSecrecyRule : Evidence := .no
  -- § 108
  abuseDependence : Evidence := .no
  economicPressure : Evidence := .no
  compelsVoting : Evidence := .no
  -- § 108a
  deceives : Evidence := .no
  errsAboutContent : Evidence := .no
  votesAgainstWill : Evidence := .no
  -- §§ 108b, 108e
  benefit : Evidence := .no
  offers : Evidence := .no
  demands : Evidence := .no
  exchangeVote : Evidence := .no
  quid : Evidence := .no
  mandateAction : Evidence := .no
  onOrder : Evidence := .no
  memberFedLand : Evidence := .no
  conformsStatus : Evidence := .no
  politicalOffice : Evidence := .no
  partyDonation : Evidence := .no
  memberMunicipal : Evidence := .no
  memberRegional : Evidence := .no
  memberFedAssembly : Evidence := .no
  memberEuropean : Evidence := .no
  memberInternational : Evidence := .no
  memberForeign : Evidence := .no
  -- §§ 108c, 108e Abs. 5
  sentenceMonths : Nat := 0
  deriving Repr

private def f (label : String) (e : Evidence) (src : String) : Guard := Guard.fact label e [src]

-- § 108d
def Act.scopeVote (h : Act) (s : String) : Guard := .any [
  f "Wahl zu einer Volksvertretung" h.parliamentElection s,
  f "Wahl der Abgeordneten des Europäischen Parlaments" h.euElection s,
  f "Sonstige Wahl oder Abstimmung des Volkes in Bund, Ländern oder Kommunen" h.otherVote s,
  f "Wahl oder Abstimmung in einem Teilgebiet eines Landes oder einer Kommune" h.subnationalVote s,
  f "Urwahl in der Sozialversicherung" h.socialInsuranceElection s]
def Act.scopeSigning (h : Act) (s : String) : Guard :=
  f "Unterschreiben eines Wahlvorschlags oder für ein Volksbegehren" h.signing s
def Act.scope (h : Act) (s : String) : Guard := .any [h.scopeVote s, h.scopeSigning s]

-- § 105
def Act.press105 (h : Act) (s : String) (organ : Guard) : Guard := .all [f "Vorsatz" h.intent s, organ,
  f "Rechtswidrig" h.unlawful s,
  .any [f "Gewalt" h.violence s, f "Drohung mit Gewalt" h.threatViolence s],
  f "Nötigung, die Befugnisse nicht oder in einem bestimmten Sinne auszuüben" h.compelsPowers s]
def Act.legis105 (h : Act) (s : String) : Guard :=
  h.press105 s (f "Gesetzgebungsorgan des Bundes oder eines Landes oder einer seiner Ausschüsse" h.legislature s)
def Act.assembly105 (h : Act) (s : String) : Guard :=
  h.press105 s (f "Bundesversammlung oder einer ihrer Ausschüsse" h.federalAssembly s)
def Act.govCourt105 (h : Act) (s : String) : Guard :=
  h.press105 s (f "Regierung oder Verfassungsgericht des Bundes oder eines Landes" h.govOrCourt s)
def Act.coerce105 (h : Act) (s : String) : Guard := h.press105 s (.any [
  f "Gesetzgebungsorgan des Bundes oder eines Landes oder einer seiner Ausschüsse" h.legislature s,
  f "Bundesversammlung oder einer ihrer Ausschüsse" h.federalAssembly s,
  f "Regierung oder Verfassungsgericht des Bundes oder eines Landes" h.govOrCourt s])
def Act.coerce105Less (h : Act) : Guard := .all [h.coerce105 s105a2, f "Minder schwerer Fall" h.lessSevere s105a2]

-- § 106
def Act.pressBase106 (h : Act) (s : String) (target : Guard) : Guard := .all [f "Vorsatz" h.intent s, target,
  f "Rechtswidrig" h.unlawful s,
  .any [f "Gewalt" h.violence s, f "Drohung mit einem empfindlichen Übel" h.evilThreat s]]
def Act.press106 (h : Act) (s : String) (target : Guard) : Guard := .all [h.pressBase106 s target,
  f "Nötigung, die Befugnisse nicht oder in einem bestimmten Sinne auszuüben" h.compelsPowers s]
def Act.presidentT (h : Act) (s : String) : Guard := f "Bundespräsident" h.president s
def Act.legisT (h : Act) (s : String) : Guard := f "Mitglied eines Gesetzgebungsorgans des Bundes oder eines Landes" h.memberLegislature s
def Act.assemblyT (h : Act) (s : String) : Guard := f "Mitglied der Bundesversammlung" h.memberAssembly s
def Act.govT (h : Act) (s : String) : Guard := f "Mitglied der Regierung oder des Verfassungsgerichts des Bundes oder eines Landes" h.memberGovCourt s
def Act.memberT (h : Act) (s : String) : Guard := .any [h.legisT s, h.assemblyT s, h.govT s]
def Act.coerce106 (h : Act) (s : String) : Guard := h.press106 s (.any [h.presidentT s, h.memberT s])
def Act.coerce106Attempt (h : Act) : Guard := .all [h.pressBase106 s106a2 (.any [h.presidentT s106a2, h.memberT s106a2]),
  f "Unmittelbares Ansetzen" h.attempted s106a2]
def Act.coerce106Severe (h : Act) : Guard := .all [h.coerce106 s106a3, f "Besonders schwerer Fall" h.severeCase s106a3]

-- § 107
def Act.means107 (h : Act) (s : String) : Guard :=
  .any [f "Gewalt" h.violence s, f "Drohung mit Gewalt" h.threatViolence s]
def Act.obstruct (h : Act) (s : String) : Guard := .all [f "Vorsatz" h.intent s, h.scope s, h.means107 s,
  f "Wahl oder Feststellung ihres Ergebnisses verhindert oder gestört" h.blocksElection s]
def Act.obstructAttempt (h : Act) (s : String) : Guard := .all [f "Vorsatz" h.intent s, h.scope s, h.means107 s,
  f "Unmittelbares Ansetzen" h.attempted s]
def Act.obstructSevere (h : Act) : Guard := .all [h.obstruct s107sev, f "Besonders schwerer Fall" h.severeCase s107sev]

-- § 107a
def Act.assisted (h : Act) (s : String) : Guard := .all [
  f "Stimmabgabe im Rahmen zulässiger Assistenz" h.assistantVote s,
  .any [f "Entgegen der Wahlentscheidung des Wahlberechtigten" h.contraryToChoice s,
        f "Ohne geäußerte Wahlentscheidung des Wahlberechtigten" h.noChoiceExpressed s]]
def Act.unauthorisedVote (h : Act) (s : String) : Guard :=
  .any [f "Unbefugt gewählt" h.votesUnauthorised s, h.assisted s]
def Act.fraud (h : Act) (s : String) : Guard := .all [f "Vorsatz" h.intent s, h.scope s,
  .any [h.unauthorisedVote s,
        f "Sonst ein unrichtiges Ergebnis der Wahl herbeigeführt" h.wrongResult s,
        f "Ergebnis verfälscht" h.falsifies s]]
def Act.assistedFraud (h : Act) : Guard := .all [f "Vorsatz" h.intent s107aa1s2, h.scope s107aa1s2, h.assisted s107aa1s2]
def Act.announce (h : Act) (s : String) : Guard := .all [f "Vorsatz" h.intent s, h.scope s,
  f "Ergebnis unrichtig verkündet oder verkünden lassen" h.announcesWrong s]
def Act.fraudAttemptOf (h : Act) (s : String) : Guard := .all [f "Vorsatz" h.intent s, h.scope s,
  .any [f "Unbefugt gewählt" h.votesUnauthorised s, h.assisted s,
        f "Unrichtiges Ergebnis herbeigeführt" h.wrongResult s, f "Ergebnis verfälscht" h.falsifies s,
        f "Ergebnis unrichtig verkündet" h.announcesWrong s],
  f "Unmittelbares Ansetzen" h.attempted s]
def Act.fraudAttempt (h : Act) : Guard := h.fraudAttemptOf s107aa3

-- § 107b
def Act.entry (h : Act) (s : String) : Guard := .any [
  f "Eintragung in die Wählerliste" h.listEntry s,
  f "Ausstellung der Wahlunterlagen für Urwahlen in der Sozialversicherung" h.socialDocs s]
def Act.regNr1 (h : Act) (s : String) : Guard := .all [f "Vorsatz" h.intent s, h.scope s,
  f "Falsche Angaben" h.falseStatements s, h.entry s]
def Act.regNr2 (h : Act) (s : String) : Guard := .all [f "Vorsatz" h.intent s, h.scope s,
  f "Anderen als Wähler eingetragen" h.entersOther s,
  f "Kenntnis, dass kein Anspruch auf Eintragung besteht" h.knowsNoClaim s]
def Act.regNr3 (h : Act) (s : String) : Guard := .all [f "Vorsatz" h.intent s, h.scope s,
  f "Eintragung eines Wahlberechtigten verhindert" h.preventsEntry s,
  f "Kenntnis der Wahlberechtigung" h.knowsEligible s]
def Act.regNr4 (h : Act) (s : String) : Guard := .all [f "Vorsatz" h.intent s, h.scope s,
  f "Als Bewerber aufstellen lassen" h.standsAsCandidate s, f "Nicht wählbar" h.notEligible s]
def Act.regTail (h : Act) : Guard := .all [
  .any [h.regNr1 s107bt, h.regNr2 s107bt, h.regNr3 s107bt, h.regNr4 s107bt],
  .neg (f "Tat in anderen Vorschriften mit schwererer Strafe bedroht" h.heavierProvision s107bt)]
def Act.socialEquivalence (h : Act) : Guard := .all [f "Vorsatz" h.intent s107ba2, h.scope s107ba2,
  f "Falsche Angaben" h.falseStatements s107ba2,
  f "Ausstellung der Wahlunterlagen für Urwahlen in der Sozialversicherung" h.socialDocs s107ba2]

-- § 107c
def Act.secrecy (h : Act) (s : String) : Guard := .all [f "Absicht, Kenntnis davon zu verschaffen, wie jemand gewählt hat" h.intent s,
  h.scope s, f "Zuwiderhandeln gegen eine dem Schutz des Wahlgeheimnisses dienende Vorschrift" h.breachesSecrecyRule s]

-- § 108
def Act.pressVoter (h : Act) (s : String) : Guard := .all [f "Vorsatz" h.intent s, h.scope s,
  f "Rechtswidrig" h.unlawful s,
  .any [f "Gewalt" h.violence s, f "Drohung mit einem empfindlichen Übel" h.evilThreat s,
        f "Missbrauch eines beruflichen oder wirtschaftlichen Abhängigkeitsverhältnisses" h.abuseDependence s,
        f "Sonstiger wirtschaftlicher Druck" h.economicPressure s]]
def Act.coerceVoter (h : Act) (s : String) : Guard := .all [h.pressVoter s,
  f "Genötigt oder gehindert, zu wählen oder das Wahlrecht in einem bestimmten Sinne auszuüben" h.compelsVoting s]
def Act.voterAttemptOf (h : Act) (s : String) : Guard := .all [h.pressVoter s, f "Unmittelbares Ansetzen" h.attempted s]
def Act.coerceVoterAttempt (h : Act) : Guard := h.voterAttemptOf s108a2
def Act.coerceVoterSevere (h : Act) : Guard := .all [h.coerceVoter s108sev, f "Besonders schwerer Fall" h.severeCase s108sev]

-- § 108a
def Act.deceptionBase (h : Act) (s : String) : Guard := .all [f "Vorsatz" h.intent s, h.scope s,
  f "Täuschung" h.deceives s]
def Act.deception (h : Act) (s : String) : Guard := .all [h.deceptionBase s,
  .any [f "Irrtum über den Inhalt der Erklärung bei der Stimmabgabe" h.errsAboutContent s,
        f "Gegen den Willen nicht oder ungültig gewählt" h.votesAgainstWill s]]
def Act.deceptionAttempt (h : Act) : Guard := .all [h.deceptionBase s108aa2, f "Unmittelbares Ansetzen" h.attempted s108aa2]

-- § 108b
def Act.bribeBase (h : Act) (s : String) : Guard := .all [f "Vorsatz" h.intent s, h.scope s,
  f "Geschenke oder andere Vorteile" h.benefit s,
  f "Dafür, dass nicht oder in einem bestimmten Sinne gewählt wird" h.exchangeVote s]
def Act.bribeGive (h : Act) (s : String) : Guard := .all [h.bribeBase s,
  f "Anbieten, Versprechen oder Gewähren" h.offers s]
def Act.bribeTake (h : Act) (s : String) : Guard := .all [h.bribeBase s,
  f "Fordern, Sich-versprechen-lassen oder Annehmen" h.demands s]

-- § 108c
def Act.listedOffence (h : Act) (s : String) : Guard := .any [
  h.obstruct s, h.obstructAttempt s, h.fraud s, h.announce s, h.fraudAttemptOf s,
  h.coerceVoter s, h.voterAttemptOf s, h.bribeGive s, h.bribeTake s]
def Act.sixMonths (h : Act) : Guard := Guard.check "Freiheitsstrafe von mindestens sechs Monaten" (6 ≤ h.sentenceMonths)
def Act.disqualify (h : Act) : Guard := .all [h.listedOffence s108c, h.sixMonths]

-- § 108e
def Act.advantage (h : Act) (s : String) : Guard := .all [f "Vorteil" h.benefit s,
  .neg (f "Annahme im Einklang mit den für die Rechtsstellung des Mitglieds maßgeblichen Vorschriften" h.conformsStatus s),
  .neg (f "Politisches Mandat oder politische Funktion" h.politicalOffice s),
  .neg (f "Nach dem Parteiengesetz zulässige Spende" h.partyDonation s)]
def Act.exchange (h : Act) (s : String) : Guard := .all [
  f "Gegenleistung für eine Handlung bei der Wahrnehmung des Mandates" h.quid s,
  f "Handlung oder Unterlassen bei der Wahrnehmung des Mandates" h.mandateAction s,
  f "Im Auftrag oder auf Weisung" h.onOrder s]
def Act.take (h : Act) (s : String) (member : Guard) : Guard := .all [f "Vorsatz" h.intent s, member,
  h.advantage s, f "Fordern, Sich-versprechen-lassen oder Annehmen" h.demands s, h.exchange s]
def Act.give (h : Act) (s : String) (member : Guard) : Guard := .all [f "Vorsatz" h.intent s, member,
  h.advantage s, f "Anbieten, Versprechen oder Gewähren" h.offers s, h.exchange s]
def Act.fedMember (h : Act) (s : String) : Guard :=
  f "Mitglied einer Volksvertretung des Bundes oder der Länder" h.memberFedLand s
def Act.mandateTake (h : Act) (s : String) : Guard := h.take s (h.fedMember s)
def Act.mandateGive (h : Act) (s : String) : Guard := h.give s (h.fedMember s)
def Act.mandateTakeLess (h : Act) : Guard := .all [h.mandateTake s108ea1l, f "Minder schwerer Fall" h.lessSevere s108ea1l]
def Act.equalMember (h : Act) (s : String) : Guard := .any [
  f "Mitglied einer Volksvertretung einer kommunalen Gebietskörperschaft" h.memberMunicipal s,
  f "Mitglied eines unmittelbar und allgemein gewählten Gremiums eines Teilgebiets" h.memberRegional s,
  f "Mitglied der Bundesversammlung" h.memberFedAssembly s,
  f "Mitglied des Europäischen Parlaments" h.memberEuropean s,
  f "Mitglied einer parlamentarischen Versammlung einer internationalen Organisation" h.memberInternational s,
  f "Mitglied eines Gesetzgebungsorgans eines ausländischen Staates" h.memberForeign s]
def Act.equalBy (h : Act) (s : String) (member : Guard) : Guard := .any [h.take s member, h.give s member]
def Act.equalOffence (h : Act) (s : String) : Guard := .any [h.take s (h.equalMember s), h.give s (h.equalMember s)]
def Act.conforms (h : Act) : Guard := .all [f "Vorteil" h.benefit s108ea4s1,
  f "Annahme im Einklang mit den für die Rechtsstellung des Mitglieds maßgeblichen Vorschriften" h.conformsStatus s108ea4s1]
def Act.exclusion (h : Act) (s : String) : Guard := .all [f "Vorteil" h.benefit s,
  .any [f "Politisches Mandat oder politische Funktion" h.politicalOffice s,
        f "Nach dem Parteiengesetz zulässige Spende" h.partyDonation s]]
def Act.office (h : Act) : Guard := .all [f "Vorteil" h.benefit s108ea4n1,
  f "Politisches Mandat oder politische Funktion" h.politicalOffice s108ea4n1]
def Act.donation (h : Act) : Guard := .all [f "Vorteil" h.benefit s108ea4n2,
  f "Nach dem Parteiengesetz zulässige Spende" h.partyDonation s108ea4n2]
def Act.mandateOffence (h : Act) (s : String) : Guard := .any [
  h.take s (.any [h.fedMember s, h.equalMember s]), h.give s (.any [h.fedMember s, h.equalMember s])]
def Act.mandateDisqualify (h : Act) : Guard := .all [h.mandateOffence s108ea5,
  Guard.check "Freiheitsstrafe von mindestens sechs Monaten" (6 ≤ h.sentenceMonths)]

def Act.findings (h : Act) : List (Branch String) :=
  let b := fun (id src : String) (out : String) (g : Guard) => (⟨id, [src], h.actor, out, g, none⟩ : Branch String)
  let t := fun (name : String) (r : Range) => s!"{name}: {r.text}"
  let m := fun (label : String) (e : Evidence) (src : String) => f label e src
  [b "stgb-105-1-1" s105n1 "Nötigung eines Gesetzgebungsorgans des Bundes oder eines Landes oder eines seiner Ausschüsse" (h.legis105 s105n1),
   b "stgb-105-1-2" s105n2 "Nötigung der Bundesversammlung oder eines ihrer Ausschüsse" (h.assembly105 s105n2),
   b "stgb-105-1-3" s105n3 "Nötigung der Regierung oder des Verfassungsgerichts des Bundes oder eines Landes" (h.govCourt105 s105n3),
   b "stgb-105-1" s105t (t "Nötigung von Verfassungsorganen" (span 12 120)) (h.coerce105 s105t),
   b "stgb-105-2" s105a2 (t "Minder schwerer Fall der Nötigung von Verfassungsorganen" (span 6 60)) h.coerce105Less,
   b "stgb-106-1-1" s106n1 "Nötigung des Bundespräsidenten" (h.press106 s106n1 (h.presidentT s106n1)),
   b "stgb-106-1-2" s106n2 "Nötigung eines Mitglieds eines Verfassungsorgans" (h.press106 s106n2 (h.memberT s106n2)),
   b "stgb-106-1-2-a" s106n2a "Nötigung eines Mitglieds eines Gesetzgebungsorgans des Bundes oder eines Landes" (h.press106 s106n2a (h.legisT s106n2a)),
   b "stgb-106-1-2-b" s106n2b "Nötigung eines Mitglieds der Bundesversammlung" (h.press106 s106n2b (h.assemblyT s106n2b)),
   b "stgb-106-1-2-c" s106n2c "Nötigung eines Mitglieds der Regierung oder des Verfassungsgerichts des Bundes oder eines Landes" (h.press106 s106n2c (h.govT s106n2c)),
   b "stgb-106-1" s106t (t "Nötigung des Bundespräsidenten und von Mitgliedern eines Verfassungsorgans" (span 3 60)) (h.coerce106 s106t),
   b "stgb-106-2" s106a2 "Der Versuch ist strafbar" h.coerce106Attempt,
   b "stgb-106-3" s106a3 (t "Besonders schwerer Fall der Nötigung von Mitgliedern eines Verfassungsorgans" (span 12 120)) h.coerce106Severe,
   b "stgb-107-1" s107t (t "Wahlbehinderung" (upTo 60)) (h.obstruct s107t),
   b "stgb-107-1-severe" s107sev (t "Besonders schwerer Fall der Wahlbehinderung" { minMonths := 12 }) h.obstructSevere,
   b "stgb-107-2" s107a2 "Der Versuch ist strafbar" (h.obstructAttempt s107a2),
   b "stgb-107a-1" s107aa1 (t "Wahlfälschung" (upTo 60)) (h.fraud s107aa1),
   b "stgb-107a-1-2" s107aa1s2 "Unbefugt wählt auch, wer im Rahmen zulässiger Assistenz entgegen der Wahlentscheidung oder ohne geäußerte Wahlentscheidung eine Stimme abgibt" h.assistedFraud,
   b "stgb-107a-2" s107aa2 (t "Unrichtige Verkündung des Wahlergebnisses" (upTo 60)) (h.announce s107aa2),
   b "stgb-107a-3" s107aa3 "Der Versuch ist strafbar" h.fraudAttempt,
   b "stgb-107b-1-1" s107bn1 "Eintragung in die Wählerliste durch falsche Angaben erwirkt" (h.regNr1 s107bn1),
   b "stgb-107b-1-2" s107bn2 "Eintragung eines Nichtberechtigten als Wähler gegen besseres Wissen" (h.regNr2 s107bn2),
   b "stgb-107b-1-3" s107bn3 "Eintragung eines Wahlberechtigten in Kenntnis seiner Wahlberechtigung verhindert" (h.regNr3 s107bn3),
   b "stgb-107b-1-4" s107bn4 "Als Bewerber aufstellen lassen, obwohl nicht wählbar" (h.regNr4 s107bn4),
   b "stgb-107b-1" s107bt (t "Fälschung von Wahlunterlagen" minorRange) h.regTail,
   b "stgb-107b-2" s107ba2 "Der Wählerliste entspricht die Ausstellung der Wahlunterlagen für Urwahlen in der Sozialversicherung" h.socialEquivalence,
   b "stgb-107c" s107c (t "Verletzung des Wahlgeheimnisses" (upTo 24)) (h.secrecy s107c),
   b "stgb-108-1" s108t (t "Wählernötigung" (upTo 60)) (h.coerceVoter s108t),
   b "stgb-108-1-severe" s108sev (t "Besonders schwerer Fall der Wählernötigung" (span 12 120)) h.coerceVoterSevere,
   b "stgb-108-2" s108a2 "Der Versuch ist strafbar" h.coerceVoterAttempt,
   b "stgb-108a-1" s108aa1 (t "Wählertäuschung" (upTo 24)) (h.deception s108aa1),
   b "stgb-108a-2" s108aa2 "Der Versuch ist strafbar" h.deceptionAttempt,
   b "stgb-108b-1" s108ba1 (t "Wählerbestechung (Geben)" (upTo 60)) (h.bribeGive s108ba1),
   b "stgb-108b-2" s108ba2 (t "Wählerbestechung (Nehmen)" (upTo 60)) (h.bribeTake s108ba2),
   b "stgb-108c" s108c "Aberkennung der Wählbarkeit und des Wahl- und Stimmrechts möglich (§ 45 Abs. 2 und 5)" h.disqualify,
   b "stgb-108d-1" s108d1 "Die §§ 107 bis 108c gelten für die genannten Wahlen und Abstimmungen" (h.scopeVote s108d1),
   b "stgb-108d-2" s108d2 "Das Unterschreiben eines Wahlvorschlags oder für ein Volksbegehren steht einer Wahl gleich" (h.scopeSigning s108d2),
   b "stgb-108e-1" s108ea1 (t "Bestechlichkeit eines Mandatsträgers" (span 12 120)) (h.mandateTake s108ea1),
   b "stgb-108e-1-less" s108ea1l (t "Minder schwerer Fall der Bestechlichkeit eines Mandatsträgers" (span 6 60)) h.mandateTakeLess,
   b "stgb-108e-2" s108ea2 (t "Bestechung eines Mandatsträgers" (span 12 120)) (h.mandateGive s108ea2),
   b "stgb-108e-3" s108ea3 "Die genannten Mitglieder stehen den Mitgliedern des Bundes und der Länder gleich" (h.equalOffence s108ea3),
   b "stgb-108e-3-1" s108ea3n1 "Mitglied einer Volksvertretung einer kommunalen Gebietskörperschaft" (h.equalBy s108ea3n1 (m "Mitglied einer Volksvertretung einer kommunalen Gebietskörperschaft" h.memberMunicipal s108ea3n1)),
   b "stgb-108e-3-2" s108ea3n2 "Mitglied eines unmittelbar und allgemein gewählten Gremiums eines Teilgebiets" (h.equalBy s108ea3n2 (m "Mitglied eines unmittelbar und allgemein gewählten Gremiums eines Teilgebiets" h.memberRegional s108ea3n2)),
   b "stgb-108e-3-3" s108ea3n3 "Mitglied der Bundesversammlung" (h.equalBy s108ea3n3 (m "Mitglied der Bundesversammlung" h.memberFedAssembly s108ea3n3)),
   b "stgb-108e-3-4" s108ea3n4 "Mitglied des Europäischen Parlaments" (h.equalBy s108ea3n4 (m "Mitglied des Europäischen Parlaments" h.memberEuropean s108ea3n4)),
   b "stgb-108e-3-5" s108ea3n5 "Mitglied einer parlamentarischen Versammlung einer internationalen Organisation" (h.equalBy s108ea3n5 (m "Mitglied einer parlamentarischen Versammlung einer internationalen Organisation" h.memberInternational s108ea3n5)),
   b "stgb-108e-3-6" s108ea3n6 "Mitglied eines Gesetzgebungsorgans eines ausländischen Staates" (h.equalBy s108ea3n6 (m "Mitglied eines Gesetzgebungsorgans eines ausländischen Staates" h.memberForeign s108ea3n6)),
   b "stgb-108e-4-1" s108ea4s1 "Kein ungerechtfertigter Vorteil: Annahme im Einklang mit den Vorschriften über die Rechtsstellung des Mitglieds" h.conforms,
   b "stgb-108e-4-2" s108ea4s2 "Kein ungerechtfertigter Vorteil bei politischem Mandat, politischer Funktion oder zulässiger Parteispende" (h.exclusion s108ea4s2),
   b "stgb-108e-4-2-1" s108ea4n1 "Kein ungerechtfertigter Vorteil: politisches Mandat oder politische Funktion" h.office,
   b "stgb-108e-4-2-2" s108ea4n2 "Kein ungerechtfertigter Vorteil: nach dem Parteiengesetz zulässige Spende" h.donation,
   b "stgb-108e-5" s108ea5 "Aberkennung der Wählbarkeit und des Wahl- und Stimmrechts möglich" h.mandateDisqualify]

namespace Examples

def leg : Act := { actor := "Anna Meier", legislature := .yes, unlawful := .yes, violence := .yes, compelsPowers := .yes }
def asmb : Act := { leg with actor := "Bernd Kohl", legislature := .no, federalAssembly := .yes }
def gov : Act := { leg with actor := "Carla Voss", legislature := .no, govOrCourt := .yes, violence := .no, threatViolence := .yes }
def pres : Act := { actor := "Dirk Wolf", president := .yes, unlawful := .yes, evilThreat := .yes, compelsPowers := .yes }
def memb : Act := { pres with actor := "Eva Lang", president := .no, memberLegislature := .yes }
def elect : Act := { actor := "Finn Ruf", parliamentElection := .yes }
def obs : Act := { elect with actor := "Gisela Roth", violence := .yes, blocksElection := .yes }
def fraud : Act := { elect with actor := "Hugo Berg", votesUnauthorised := .yes }
def reg : Act := { elect with actor := "Ida Lenz", falseStatements := .yes, listEntry := .yes }
def secret : Act := { elect with actor := "Jan Krug", breachesSecrecyRule := .yes }
def voter : Act := { elect with actor := "Kira Dahl", unlawful := .yes, evilThreat := .yes, compelsVoting := .yes }
def decep : Act := { elect with actor := "Lutz Hahn", deceives := .yes, errsAboutContent := .yes }
def bribe : Act := { elect with actor := "Mara Senf", benefit := .yes, exchangeVote := .yes, offers := .yes }
def mp : Act := { actor := "Nils Brandt", memberFedLand := .yes, benefit := .yes, offers := .yes, quid := .yes, mandateAction := .yes, onOrder := .yes }
def mpTake : Act := { mp with actor := "Olga Pohl", offers := .no, demands := .yes }

theorem organ_coercion_needs_organ_means_and_compulsion :
    (leg.legis105 s105n1).established ∧ (asmb.assembly105 s105n2).established ∧ (gov.govCourt105 s105n3).established ∧
    (leg.coerce105 s105t).established ∧ ({ leg with lessSevere := .yes } : Act).coerce105Less.established ∧
    (pres.coerce106 s106t).established ∧ (memb.coerce106 s106t).established ∧
    ({ memb with attempted := .yes, compelsPowers := .no } : Act).coerce106Attempt.established ∧
    ({ pres with severeCase := .yes } : Act).coerce106Severe.established ∧
    (({ leg with legislature := .no } : Act).coerce105 s105t).established false ∧
    (({ leg with unlawful := .no } : Act).coerce105 s105t).established false ∧
    (({ leg with violence := .no } : Act).coerce105 s105t).established false ∧
    (({ leg with violence := .no, evilThreat := .yes } : Act).coerce105 s105t).established false ∧
    (({ leg with compelsPowers := .no } : Act).coerce105 s105t).established false ∧
    leg.coerce105Less.established false ∧
    (({ pres with president := .no } : Act).coerce106 s106t).established false ∧
    (({ pres with evilThreat := .no } : Act).coerce106 s106t).established false ∧
    (({ pres with compelsPowers := .no } : Act).coerce106 s106t).established false ∧
    pres.coerce106Severe.established false ∧ pres.coerce106Attempt.established false := by
  decide +kernel

theorem election_offences_need_a_covered_vote_and_means :
    (obs.obstruct s107t).established ∧ (({ obs with parliamentElection := .no, signing := .yes } : Act).obstruct s107t).established ∧
    (({ obs with blocksElection := .no, attempted := .yes } : Act).obstructAttempt s107a2).established ∧
    ({ obs with severeCase := .yes } : Act).obstructSevere.established ∧
    (({ obs with violence := .no, threatViolence := .yes } : Act).obstruct s107t).established ∧
    (elect.scopeVote s108d1).established ∧ (({ elect with signing := .yes, parliamentElection := .no } : Act).scopeSigning s108d2).established ∧
    (({ obs with parliamentElection := .no } : Act).obstruct s107t).established false ∧
    (({ obs with blocksElection := .no } : Act).obstruct s107t).established false ∧
    (({ obs with violence := .no } : Act).obstruct s107t).established false ∧
    (({ obs with evilThreat := .yes, violence := .no } : Act).obstruct s107t).established false ∧
    (obs.obstructAttempt s107a2).established false ∧ obs.obstructSevere.established false ∧
    (elect.scopeSigning s108d2).established false := by
  decide +kernel

theorem electoral_fraud_needs_unauthorised_act_or_false_result :
    (fraud.fraud s107aa1).established ∧ ({ elect with assistantVote := .yes, noChoiceExpressed := .yes } : Act).assistedFraud.established ∧
    (({ elect with assistantVote := .yes, contraryToChoice := .yes } : Act).fraud s107aa1).established ∧
    (({ elect with falsifies := .yes } : Act).fraud s107aa1).established ∧
    (({ elect with announcesWrong := .yes } : Act).announce s107aa2).established ∧
    ({ elect with votesUnauthorised := .yes, attempted := .yes } : Act).fraudAttempt.established ∧
    (({ fraud with votesUnauthorised := .no } : Act).fraud s107aa1).established false ∧
    ({ elect with assistantVote := .yes } : Act).assistedFraud.established false ∧
    (({ fraud with parliamentElection := .no } : Act).fraud s107aa1).established false ∧
    (({ fraud with intent := .no } : Act).fraud s107aa1).established false ∧
    (elect.announce s107aa2).established false ∧ fraud.fraudAttempt.established false := by
  decide +kernel

theorem election_document_forgery_needs_knowledge_and_no_heavier_offence :
    (reg.regNr1 s107bn1).established ∧ reg.regTail.established ∧
    (({ reg with listEntry := .no, socialDocs := .yes } : Act).regNr1 s107bn1).established ∧
    ({ reg with listEntry := .no, socialDocs := .yes } : Act).socialEquivalence.established ∧
    (({ elect with entersOther := .yes, knowsNoClaim := .yes } : Act).regNr2 s107bn2).established ∧
    (({ elect with preventsEntry := .yes, knowsEligible := .yes } : Act).regNr3 s107bn3).established ∧
    (({ elect with standsAsCandidate := .yes, notEligible := .yes } : Act).regNr4 s107bn4).established ∧
    ({ reg with heavierProvision := .yes } : Act).regTail.established false ∧
    (({ reg with falseStatements := .no } : Act).regNr1 s107bn1).established false ∧
    (({ elect with entersOther := .yes } : Act).regNr2 s107bn2).established false ∧
    (({ elect with preventsEntry := .yes } : Act).regNr3 s107bn3).established false ∧
    (({ elect with standsAsCandidate := .yes } : Act).regNr4 s107bn4).established false ∧
    reg.socialEquivalence.established false := by
  decide +kernel

theorem voter_offences_need_means_effect_and_exchange :
    (voter.coerceVoter s108t).established ∧ (({ voter with evilThreat := .no, abuseDependence := .yes } : Act).coerceVoter s108t).established ∧
    ({ voter with compelsVoting := .no, attempted := .yes } : Act).coerceVoterAttempt.established ∧
    ({ voter with severeCase := .yes } : Act).coerceVoterSevere.established ∧
    (decep.deception s108aa1).established ∧ (({ decep with errsAboutContent := .no, votesAgainstWill := .yes } : Act).deception s108aa1).established ∧
    (bribe.bribeGive s108ba1).established ∧ (({ bribe with offers := .no, demands := .yes } : Act).bribeTake s108ba2).established ∧
    (secret.secrecy s107c).established ∧
    (({ voter with evilThreat := .no } : Act).coerceVoter s108t).established false ∧
    (({ voter with compelsVoting := .no } : Act).coerceVoter s108t).established false ∧
    (({ voter with unlawful := .no } : Act).coerceVoter s108t).established false ∧
    (({ decep with deceives := .no } : Act).deception s108aa1).established false ∧
    (({ decep with errsAboutContent := .no } : Act).deception s108aa1).established false ∧
    (({ bribe with exchangeVote := .no } : Act).bribeGive s108ba1).established false ∧
    (({ bribe with benefit := .no } : Act).bribeGive s108ba1).established false ∧
    (bribe.bribeTake s108ba2).established false ∧
    (({ secret with breachesSecrecyRule := .no } : Act).secrecy s107c).established false ∧
    (({ secret with intent := .no } : Act).secrecy s107c).established false := by
  decide +kernel

theorem disqualification_needs_listed_offence_and_six_months :
    ({ obs with sentenceMonths := 6 } : Act).disqualify.established ∧ ({ bribe with sentenceMonths := 8 } : Act).disqualify.established ∧
    ({ obs with sentenceMonths := 5 } : Act).disqualify.established false ∧
    ({ secret with sentenceMonths := 12 } : Act).disqualify.established false ∧
    ({ decep with sentenceMonths := 12 } : Act).disqualify.established false ∧
    ({ reg with sentenceMonths := 12 } : Act).disqualify.established false ∧
    ({ mp with sentenceMonths := 12 } : Act).disqualify.established false ∧
    ({ mp with sentenceMonths := 6 } : Act).mandateDisqualify.established ∧
    ({ mp with sentenceMonths := 3 } : Act).mandateDisqualify.established false ∧
    (span 12 120).valid ∧ minorRange.valid ∧ (upTo 60).valid := by
  decide +kernel

theorem mandate_bribery_needs_unjustified_advantage_exchange_and_instruction :
    (mp.mandateGive s108ea2).established ∧ (mpTake.mandateTake s108ea1).established ∧
    ({ mpTake with lessSevere := .yes } : Act).mandateTakeLess.established ∧
    (({ mp with memberFedLand := .no, memberMunicipal := .yes } : Act).equalOffence s108ea3).established ∧
    (({ mp with memberFedLand := .no, memberEuropean := .yes } : Act).equalBy s108ea3n4 (f "Mitglied des Europäischen Parlaments" .yes s108ea3n4)).established ∧
    ({ mp with conformsStatus := .yes } : Act).conforms.established ∧
    ({ mp with politicalOffice := .yes } : Act).office.established ∧
    ({ mp with partyDonation := .yes } : Act).donation.established ∧
    (({ mp with benefit := .no } : Act).mandateGive s108ea2).established false ∧
    (({ mp with conformsStatus := .yes } : Act).mandateGive s108ea2).established false ∧
    (({ mp with politicalOffice := .yes } : Act).mandateGive s108ea2).established false ∧
    (({ mp with partyDonation := .yes } : Act).mandateGive s108ea2).established false ∧
    (({ mp with quid := .no } : Act).mandateGive s108ea2).established false ∧
    (({ mp with mandateAction := .no } : Act).mandateGive s108ea2).established false ∧
    (({ mp with onOrder := .no } : Act).mandateGive s108ea2).established false ∧
    (({ mp with memberFedLand := .no } : Act).mandateGive s108ea2).established false ∧
    (mp.mandateTake s108ea1).established false ∧ mp.conforms.established false ∧
    (({ mp with memberFedLand := .no } : Act).equalOffence s108ea3).established false := by
  decide +kernel

private def demo (id description : String) (h : Act) : PackageCase :=
  ⟨"stgb-" ++ id, description, h.findings, none, [],
    ["Vorsatz, Rechtswidrigkeit, Nötigungsmittel und -erfolg, die Art der Wahl, Täuschung, Vorteil, Unrechtsvereinbarung, Mandatsträgereigenschaft, die verhängte Strafe sowie besonders schwere und minder schwere Fälle sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "105-legislature" "Eine Gruppe dringt gewaltsam in den Landtag ein und zwingt den Ausschuss, einen Beschluss nicht zu fassen." leg,
  demo "105-assembly" "Der Täter zwingt die Bundesversammlung mit Gewalt, einen Kandidaten zu wählen." asmb,
  demo "105-government" "Der Täter droht der Landesregierung mit Gewalt, damit sie ein Gesetz zurückzieht." gov,
  demo "105-less" "Die Nötigung des Landtags ist ein minder schwerer Fall." { leg with lessSevere := .yes },
  demo "105-no-organ" "Der Genötigte ist kein Verfassungsorgan, sondern ein Gemeinderat." { leg with legislature := .no },
  demo "105-no-compulsion" "Die Gewalt zielt nicht darauf, Befugnisse auszuüben." { leg with compelsPowers := .no },
  demo "106-president" "Der Täter droht dem Bundespräsidenten mit einem empfindlichen Übel, damit er ein Gesetz nicht unterzeichnet." pres,
  demo "106-member" "Der Täter bedroht einen Abgeordneten, damit er gegen ein Gesetz stimmt." memb,
  demo "106-assembly-member" "Der Täter nötigt ein Mitglied der Bundesversammlung mit Gewalt, bei der Wahl nicht mitzuwirken." { memb with memberLegislature := .no, memberAssembly := .yes },
  demo "106-minister" "Der Täter bedroht eine Landesministerin mit einem empfindlichen Übel, damit sie eine Verordnung nicht erlässt." { memb with memberLegislature := .no, memberGovCourt := .yes },
  demo "106-attempt" "Der Täter setzt zur Nötigung einer Abgeordneten an, erreicht aber keine Wirkung." { memb with attempted := .yes, compelsPowers := .no },
  demo "106-severe" "Der Täter nötigt den Bundespräsidenten in einem besonders schweren Fall." { pres with severeCase := .yes },
  demo "106-no-evil" "Es liegt weder Gewalt noch die Drohung mit einem empfindlichen Übel vor." { pres with evilThreat := .no },
  demo "107-obstruct" "Der Täter sperrt mit Gewalt ein Wahllokal und verhindert die Stimmabgabe bei der Landtagswahl." obs,
  demo "107-attempt" "Der Täter droht mit Gewalt, scheitert aber vor der Störung der Wahl." { obs with blocksElection := .no, attempted := .yes },
  demo "107-severe" "Die Gewalt gegen die Wahl ist ein besonders schwerer Fall." { obs with severeCase := .yes },
  demo "107-signing" "Der Täter hindert mit Gewalt das Unterschreiben für ein Volksbegehren." { obs with parliamentElection := .no, signing := .yes },
  demo "107-no-election" "Die Versammlung ist keine von § 108d erfasste Wahl." { obs with parliamentElection := .no },
  demo "107a-vote" "Der Täter wählt in der Landtagswahl mit dem Wahlschein eines anderen." fraud,
  demo "107a-assist" "Die Wahlhelferin gibt für einen Wähler ohne geäußerte Wahlentscheidung eine Stimme ab." { elect with assistantVote := .yes, noChoiceExpressed := .yes },
  demo "107a-announce" "Der Wahlleiter verkündet ein unrichtiges Ergebnis." { elect with announcesWrong := .yes },
  demo "107a-attempt" "Der Täter setzt zur Fälschung des Ergebnisses an." { elect with falsifies := .yes, attempted := .yes },
  demo "107a-lawful" "Der Täter gibt seine eigene Stimme rechtmäßig ab." elect,
  demo "107b-false" "Der Täter erwirkt seine Eintragung in die Wählerliste durch falsche Angaben." reg,
  demo "107b-enter-other" "Der Sachbearbeiter trägt wissentlich einen Nichtberechtigten als Wähler ein." { elect with entersOther := .yes, knowsNoClaim := .yes },
  demo "107b-prevent" "Der Täter verhindert die Eintragung eines ihm bekannten Wahlberechtigten." { elect with preventsEntry := .yes, knowsEligible := .yes },
  demo "107b-candidate" "Der Täter lässt sich als Bewerber aufstellen, obwohl er nicht wählbar ist." { elect with standsAsCandidate := .yes, notEligible := .yes },
  demo "107b-social" "Der Täter erschleicht Wahlunterlagen für die Sozialversicherungswahl durch falsche Angaben." { reg with listEntry := .no, socialDocs := .yes },
  demo "107b-heavier" "Die Tat ist in einer anderen Vorschrift mit schwererer Strafe bedroht." { reg with heavierProvision := .yes },
  demo "107c-secrecy" "Der Täter fotografiert absichtlich Stimmzettel, um zu erfahren, wie gewählt wurde." secret,
  demo "107c-no-intent" "Der Täter verstößt gegen die Vorschrift, ohne wissen zu wollen, wie gewählt wurde." { secret with intent := .no },
  demo "108-threat" "Der Täter droht einem Wähler mit einem empfindlichen Übel, damit er nicht wählt." voter,
  demo "108-dependence" "Der Arbeitgeber missbraucht die Abhängigkeit seines Angestellten, damit dieser eine Partei wählt." { voter with evilThreat := .no, abuseDependence := .yes },
  demo "108-attempt" "Der Täter setzt zur Wählernötigung an, der Wähler lässt sich nicht beeinflussen." { voter with compelsVoting := .no, attempted := .yes },
  demo "108-severe" "Die Wählernötigung ist ein besonders schwerer Fall." { voter with severeCase := .yes },
  demo "108-no-pressure" "Der Täter wirbt nur mit Argumenten." { voter with evilThreat := .no },
  demo "108a-deception" "Der Täter täuscht einen Wähler so, dass er sich über den Inhalt seiner Erklärung irrt." decep,
  demo "108a-against-will" "Der Täter erreicht durch Täuschung, dass der Wähler gegen seinen Willen ungültig wählt." { decep with errsAboutContent := .no, votesAgainstWill := .yes },
  demo "108a-attempt" "Der Täter setzt zur Täuschung an, der Wähler durchschaut sie." { decep with errsAboutContent := .no, attempted := .yes },
  demo "108a-no-deception" "Der Wähler irrt aus eigenem Versehen." { decep with deceives := .no },
  demo "108b-give" "Der Täter bietet einem Wähler Geld, damit er eine bestimmte Partei wählt." bribe,
  demo "108b-take" "Der Wähler fordert Geld dafür, dass er in einem bestimmten Sinne wählt." { bribe with offers := .no, demands := .yes },
  demo "108b-no-exchange" "Die Zuwendung steht in keinem Zusammenhang mit der Stimmabgabe." { bribe with exchangeVote := .no },
  demo "108c-disqualify" "Der Täter der Wahlbehinderung wird zu einer Freiheitsstrafe von sechs Monaten verurteilt." { obs with sentenceMonths := 6 },
  demo "108c-short" "Die verhängte Freiheitsstrafe beträgt nur fünf Monate." { obs with sentenceMonths := 5 },
  demo "108c-unlisted" "Der Täter wird wegen Verletzung des Wahlgeheimnisses zu zwölf Monaten verurteilt." { secret with sentenceMonths := 12 },
  demo "108e-give" "Ein Unternehmer verspricht einem Landtagsabgeordneten Geld, damit er auf seine Weisung einen Antrag einbringt." mp,
  demo "108e-take" "Eine Bundestagsabgeordnete lässt sich Geld versprechen und stimmt auf Weisung ab." { mpTake with actor := "Olga Pohl" },
  demo "108e-less" "Die Bestechlichkeit ist ein minder schwerer Fall." { mpTake with lessSevere := .yes },
  demo "108e-municipal" "Ein Gemeinderat nimmt Geld für ein Abstimmungsverhalten auf Weisung an." { mpTake with memberFedLand := .no, memberMunicipal := .yes },
  demo "108e-european" "Ein Abgeordneter des Europäischen Parlaments erhält Geld für eine Handlung auf Weisung." { mp with memberFedLand := .no, memberEuropean := .yes },
  demo "108e-assembly" "Ein Mitglied der Bundesversammlung nimmt einen Vorteil für sein Votum auf Weisung an." { mpTake with memberFedLand := .no, memberFedAssembly := .yes },
  demo "108e-region" "Ein Mitglied eines unmittelbar gewählten Bezirksgremiums erhält einen Vorteil auf Weisung." { mp with memberFedLand := .no, memberRegional := .yes },
  demo "108e-international" "Ein Mitglied einer parlamentarischen Versammlung einer internationalen Organisation nimmt einen Vorteil auf Weisung an." { mpTake with memberFedLand := .no, memberInternational := .yes },
  demo "108e-foreign" "Ein Abgeordneter eines ausländischen Parlaments erhält einen Vorteil für eine Handlung auf Weisung." { mp with memberFedLand := .no, memberForeign := .yes },
  demo "108e-conforming" "Die Annahme steht im Einklang mit den Vorschriften zur Rechtsstellung des Mitglieds." { mp with conformsStatus := .yes },
  demo "108e-office" "Der Vorteil ist ein politisches Amt." { mp with politicalOffice := .yes },
  demo "108e-donation" "Der Vorteil ist eine nach dem Parteiengesetz zulässige Spende." { mp with partyDonation := .yes },
  demo "108e-no-instruction" "Der Abgeordnete handelt nicht im Auftrag oder auf Weisung." { mp with onOrder := .no },
  demo "108e-disqualify" "Ein Abgeordneter wird wegen Bestechlichkeit zu zwölf Monaten verurteilt." { mpTake with sentenceMonths := 12 }
]

end Examples

def package : Package := ⟨"election-offences",
  "Nötigung von Verfassungsorganen, Wahlstraftaten und Bestechlichkeit und Bestechung von Mandatsträgern nach §§ 105 bis 108e StGB",
  Examples.cases⟩

end GermanLegalLean.StGB.ElectionOffences
