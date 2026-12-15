import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.KSchG.WorksCouncilProtection

open BGB (Branch Package PackageCase)

abbrev organsSource := "kschg.14.1.organs-excluded"
abbrev managingDirectorsSource := "kschg.14.2.managing-directors-exception"
abbrev duringTermSource := "kschg.15.1.council-member-during-term"
abbrev afterTermSource := "kschg.15.1.after-term-one-year"
abbrev personalratSource := "kschg.15.2.personalrat"
abbrev electionBoardSource := "kschg.15.3.election-board-candidates"
abbrev inviterSource := "kschg.15.3a.inviter-protection"
abbrev preparatorySource := "kschg.15.3b.preparatory-acts"
abbrev closureSource := "kschg.15.4.closure-of-business"
abbrev transferSource := "kschg.15.5.transfer-other-department"
abbrev newEmploymentSource := "kschg.16.1.new-employment-one-week"

/-- Rollen nach §§ 14, 15 KSchG und § 16 KSchG. -/
inductive Role where
  | betriebsrat
  | bordvertretung
  | seebetriebsrat
  | jugendVertretung
  | personalrat
  | wahlvorstand
  | wahlbewerber
  | einlader
  | antragsteller
  | vorbereiter
  | organ
  | geschaeftsfuehrer
  | anderer
  deriving BEq, DecidableEq, Repr

/-- Monatsfrist nach Amtszeitende bzw. nach Bekanntgabe des Wahlergebnisses
    sowie der Drei-Monats-Schutz in § 15 Abs. 3a und Abs. 3b. -/
def limitFor : Role → Nat
  | .bordvertretung => 6
  | .wahlvorstand => 6
  | .wahlbewerber => 6
  | .einlader => 3
  | .antragsteller => 3
  | .vorbereiter => 3
  | .organ => 0
  | .geschaeftsfuehrer => 0
  | .anderer => 0
  | _ => 12

def withinMonths (monthsSinceEnd limit : Nat) : Bool := monthsSinceEnd ≤ limit

def withinMonthsFor (role : Role) (months : Nat) : Bool :=
  withinMonths months (limitFor role)

def isFirstSix (position : Nat) : Bool := position ≤ 6

def isFirstThree (position : Nat) : Bool := position ≤ 3

/-- § 15 Abs. 3a: erste sechs in der Einladung, erste drei in der Antragstellung. -/
def withinPositionLimit : Role → Nat → Bool
  | .antragsteller, position => isFirstThree position
  | _, position => isFirstSix position

/-- § 16: Erklärung binnen einer Woche nach Rechtskraft; Tick sind abstrakte Tageszahlen. -/
def withinOneWeek (rechtskraftTick erklaerungTick : Nat) : Bool :=
  erklaerungTick ≤ rechtskraftTick + 7

def isAbs1Role : Role → Bool
  | .betriebsrat => true
  | .bordvertretung => true
  | .seebetriebsrat => true
  | .jugendVertretung => true
  | _ => false

def isPersonalratRole : Role → Bool
  | .personalrat => true
  | .jugendVertretung => true
  | _ => false

def isElectionRole : Role → Bool
  | .wahlvorstand => true
  | .wahlbewerber => true
  | _ => false

structure CouncilProtection where
  actor : String
  role : Role := .betriebsrat
  memberKind : Evidence := .yes
  duringTerm : Bool := true
  importantReason : Evidence := .no
  consentGivenOrReplaced : Evidence := .no
  courtEndedMembership : Evidence := .no
  electionMember : Evidence := .no
  beforeElectionResult : Bool := false
  monthsSinceElectionResult : Nat := 0
  courtReplacedElectionBoard : Evidence := .no
  inviterAct : Evidence := .no
  listPosition : Nat := 1
  monthsSinceInvitation : Nat := 0
  electionHeld : Evidence := .yes
  preparatoryAct : Evidence := .no
  declarationMade : Evidence := .no
  personConductReason : Evidence := .no
  monthsSinceDeclaration : Nat := 0
  beforeInvitation : Bool := false
  organMember : Evidence := .no
  organContext : Evidence := .no
  managingAuthority : Evidence := .no
  businessClosure : Evidence := .no
  departmentClosure : Evidence := .no
  protectedPerson : Evidence := .no
  transferPossible : Evidence := .no
  compellingOperational : Evidence := .no
  closureTick : Nat := 0
  terminationTick : Nat := 0
  courtFoundInvalid : Evidence := .no
  newEmployment : Evidence := .no
  rechtskraftTick : Nat := 0
  erklaerungTick : Nat := 0
  monthsSinceEnd : Nat := 0
  deriving Repr

/-- § 14 Abs. 1: Vorschriften dieses Abschnitts gelten nicht für Organmitglieder. -/
def CouncilProtection.organsExcluded (t : CouncilProtection) : Guard := .all [
  .fact "Betrieb einer juristischen Person oder einer Personengesamtheit" t.organContext [organsSource],
  .fact "Mitglied des Organs, das zur gesetzlichen Vertretung berufen ist, oder berufene Vertretungsperson" t.organMember [organsSource],
  .check "Rolle ist Organmitglied (§ 14 Abs. 1)" (t.role == .organ)]

/-- § 14 Abs. 2: Geschäftsführer u. ä. mit Einstellungs- und Entlassungsbefugnis. -/
def CouncilProtection.managingDirectorException (t : CouncilProtection) : Guard := .all [
  .fact "Zur selbständigen Einstellung oder Entlassung von Arbeitnehmern berechtigt" t.managingAuthority [managingDirectorsSource],
  .check "Rolle Geschäftsführer, Betriebsleiter oder ähnlicher leitender Angestellter (§ 14 Abs. 2)" (t.role == .geschaeftsfuehrer)]

/-- § 15 Abs. 1 Satz 1: während der Amtszeit nur bei wichtigem Grund und Zustimmung nach § 103 BetrVG. -/
def CouncilProtection.duringTermProtection (t : CouncilProtection) : Guard := .all [
  .fact "Mitglied eines Betriebsrats, einer Jugend- und Auszubildendenvertretung, einer Bordvertretung oder eines Seebetriebsrats (§ 15 Abs. 1 Satz 1)" t.memberKind [duringTermSource],
  .check "Rolle nach § 15 Abs. 1" (isAbs1Role t.role),
  .check "Während der Amtszeit" t.duringTerm,
  .deny (.all [
    .fact "Tatsachen berechtigen zur Kündigung aus wichtigem Grund ohne Einhaltung einer Kündigungsfrist" t.importantReason [duringTermSource],
    .fact "Nach § 103 BetrVG erforderliche Zustimmung liegt vor oder ist durch gerichtliche Entscheidung ersetzt" t.consentGivenOrReplaced [duringTermSource]])]

/-- § 15 Abs. 1 Satz 2: nach der Amtszeit nur wichtiger Grund, 1 Jahr / 6 Monate Bordvertretung. -/
def CouncilProtection.afterTermProtection (t : CouncilProtection) : Guard := .all [
  .fact "Mitglied eines Betriebsrats, einer Jugend- und Auszubildendenvertretung, einer Bordvertretung oder eines Seebetriebsrats (§ 15 Abs. 1 Satz 2)" t.memberKind [afterTermSource],
  .check "Rolle nach § 15 Abs. 1" (isAbs1Role t.role),
  .check "Nach Beendigung der Amtszeit" !t.duringTerm,
  .check "Innerhalb der Frist nach Beendigung der Amtszeit (12 Monate, Bordvertretung 6 Monate)" (withinMonthsFor t.role t.monthsSinceEnd),
  .deny (.fact "Tatsachen berechtigen zur Kündigung aus wichtigem Grund ohne Einhaltung einer Kündigungsfrist" t.importantReason [afterTermSource]),
  .deny (.fact "Die Beendigung der Mitgliedschaft beruht auf einer gerichtlichen Entscheidung" t.courtEndedMembership [afterTermSource])]

/-- § 15 Abs. 2 Satz 1: Personalvertretung während der Amtszeit mit erforderlicher Zustimmung. -/
def CouncilProtection.personalratDuringTerm (t : CouncilProtection) : Guard := .all [
  .fact "Mitglied einer Personalvertretung, einer Jugend- und Auszubildendenvertretung oder einer Jugendvertretung (§ 15 Abs. 2 Satz 1)" t.memberKind [personalratSource],
  .check "Rolle nach § 15 Abs. 2" (isPersonalratRole t.role),
  .check "Während der Amtszeit" t.duringTerm,
  .deny (.all [
    .fact "Tatsachen berechtigen zur Kündigung aus wichtigem Grund ohne Einhaltung einer Kündigungsfrist" t.importantReason [personalratSource],
    .fact "Nach dem Personalvertretungsrecht erforderliche Zustimmung liegt vor oder ist durch gerichtliche Entscheidung ersetzt" t.consentGivenOrReplaced [personalratSource]])]

/-- § 15 Abs. 2 Satz 2: Personalvertretung nach der Amtszeit innerhalb eines Jahres, nur wichtiger Grund. -/
def CouncilProtection.personalratAfterTerm (t : CouncilProtection) : Guard := .all [
  .fact "Mitglied einer Personalvertretung, einer Jugend- und Auszubildendenvertretung oder einer Jugendvertretung (§ 15 Abs. 2 Satz 2)" t.memberKind [personalratSource],
  .check "Rolle nach § 15 Abs. 2" (isPersonalratRole t.role),
  .check "Nach Beendigung der Amtszeit" !t.duringTerm,
  .check "Innerhalb eines Jahres nach Beendigung der Amtszeit" (withinMonthsFor t.role t.monthsSinceEnd),
  .deny (.fact "Tatsachen berechtigen zur Kündigung aus wichtigem Grund ohne Einhaltung einer Kündigungsfrist" t.importantReason [personalratSource]),
  .deny (.fact "Die Beendigung der Mitgliedschaft beruht auf einer gerichtlichen Entscheidung" t.courtEndedMembership [personalratSource])]

def CouncilProtection.personalratProtection (t : CouncilProtection) : Guard :=
  .any [t.personalratDuringTerm, t.personalratAfterTerm]

/-- § 15 Abs. 3 Satz 1: Wahlvorstand/Wahlbewerber bis zur Bekanntgabe des Wahlergebnisses. -/
def CouncilProtection.electionBoardBeforeResult (t : CouncilProtection) : Guard := .all [
  .fact "Mitglied eines Wahlvorstands oder Wahlbewerber (§ 15 Abs. 3 Satz 1)" t.electionMember [electionBoardSource],
  .check "Rolle Wahlvorstand oder Wahlbewerber" (isElectionRole t.role),
  .check "Bis zur Bekanntgabe des Wahlergebnisses" t.beforeElectionResult,
  .deny (.all [
    .fact "Tatsachen berechtigen zur Kündigung aus wichtigem Grund ohne Einhaltung einer Kündigungsfrist" t.importantReason [electionBoardSource],
    .fact "Erforderliche Zustimmung nach § 103 BetrVG oder Personalvertretungsrecht liegt vor oder ist ersetzt" t.consentGivenOrReplaced [electionBoardSource]])]

/-- § 15 Abs. 3 Satz 2: innerhalb von sechs Monaten nach Bekanntgabe des Wahlergebnisses. -/
def CouncilProtection.electionBoardAfterResult (t : CouncilProtection) : Guard := .all [
  .fact "Mitglied eines Wahlvorstands oder Wahlbewerber (§ 15 Abs. 3 Satz 2)" t.electionMember [electionBoardSource],
  .check "Rolle Wahlvorstand oder Wahlbewerber" (isElectionRole t.role),
  .check "Nach Bekanntgabe des Wahlergebnisses" !t.beforeElectionResult,
  .check "Innerhalb von sechs Monaten nach Bekanntgabe des Wahlergebnisses" (withinMonthsFor t.role t.monthsSinceElectionResult),
  .deny (.fact "Tatsachen berechtigen zur Kündigung aus wichtigem Grund ohne Einhaltung einer Kündigungsfrist" t.importantReason [electionBoardSource]),
  .deny (.fact "Der Wahlvorstand ist durch gerichtliche Entscheidung durch einen anderen Wahlvorstand ersetzt worden" t.courtReplacedElectionBoard [electionBoardSource])]

def CouncilProtection.electionBoardProtection (t : CouncilProtection) : Guard :=
  .any [t.electionBoardBeforeResult, t.electionBoardAfterResult]

/-- § 15 Abs. 3a Satz 1: Einladung/Antragstellung bis zur Bekanntgabe, erste sechs/drei Personen. -/
def CouncilProtection.inviterUntilResult (t : CouncilProtection) : Guard := .all [
  .fact "Lädt zu einer Betriebs-, Wahl- oder Bordversammlung ein oder beantragt die Bestellung eines Wahlvorstands (§ 15 Abs. 3a Satz 1)" t.inviterAct [inviterSource],
  .check "Erste sechs in der Einladung bzw. erste drei in der Antragstellung aufgeführte Arbeitnehmer" (withinPositionLimit t.role t.listPosition),
  .check "Bis zur Bekanntgabe des Wahlergebnisses" t.beforeElectionResult,
  .deny (.fact "Tatsachen berechtigen zur Kündigung aus wichtigem Grund ohne Einhaltung einer Kündigungsfrist" t.importantReason [inviterSource])]

/-- § 15 Abs. 3a Satz 2: Wird nicht gewählt, Schutz für drei Monate ab Einladung/Antragstellung. -/
def CouncilProtection.inviterNotElected (t : CouncilProtection) : Guard := .all [
  .fact "Lädt ein oder beantragt die Bestellung eines Wahlvorstands (§ 15 Abs. 3a Satz 2)" t.inviterAct [inviterSource],
  .check "Erste sechs in der Einladung bzw. erste drei in der Antragstellung aufgeführte Arbeitnehmer" (withinPositionLimit t.role t.listPosition),
  .check "Innerhalb von drei Monaten nach Einladung oder Antragstellung" (withinMonths t.monthsSinceInvitation 3),
  .deny (.fact "Tatsachen berechtigen zur Kündigung aus wichtigem Grund ohne Einhaltung einer Kündigungsfrist" t.importantReason [inviterSource]),
  .deny (.fact "Ein Betriebsrat, eine Jugend- und Auszubildendenvertretung, eine Bordvertretung oder ein Seebetriebsrat wird gewählt" t.electionHeld [inviterSource])]

def CouncilProtection.inviterProtection (t : CouncilProtection) : Guard :=
  .any [t.inviterUntilResult, t.inviterNotElected]

/-- § 15 Abs. 3b: Vorbereitungshandlungen mit beglaubigter Erklärung, längstens drei Monate. -/
def CouncilProtection.preparatoryProtection (t : CouncilProtection) : Guard := .all [
  .fact "Nimmt Vorbereitungshandlungen zur Errichtung eines Betriebsrats oder einer Bordvertretung vor" t.preparatoryAct [preparatorySource],
  .fact "Öffentlich beglaubigte Erklärung über die Errichtungsabsicht ist abgegeben" t.declarationMade [preparatorySource],
  .fact "Die Kündigung erfolgt aus Gründen, die in der Person oder dem Verhalten des Arbeitnehmers liegen" t.personConductReason [preparatorySource],
  .check "Rolle vorbereitende Person (§ 15 Abs. 3b)" (t.role == .vorbereiter),
  .check "Vor der Einladung zu einer Betriebs-, Wahl- oder Bordversammlung" t.beforeInvitation,
  .check "Längstens drei Monate seit Abgabe der Erklärung" (withinMonths t.monthsSinceDeclaration 3),
  .deny (.fact "Tatsachen berechtigen zur Kündigung aus wichtigem Grund ohne Einhaltung einer Kündigungsfrist" t.importantReason [preparatorySource])]

/-- § 15 Abs. 4: Stilllegung des Betriebs, Kündigung frühestens zum Stillegungszeitpunkt. -/
def CouncilProtection.closureProtection (t : CouncilProtection) : Guard := .all [
  .fact "Der Betrieb wird stillgelegt" t.businessClosure [closureSource],
  .fact "Person ist eine der in § 15 Abs. 1 bis 3a genannten Personen" t.protectedPerson [closureSource],
  .check "Kündigung frühestens zum Zeitpunkt der Stillegung (Stillegungs-Tick ≤ Kündigungs-Tick)" (t.closureTick ≤ t.terminationTick),
  .deny (.fact "Frühere Kündigung ist durch zwingende betriebliche Erfordernisse bedingt" t.compellingOperational [closureSource])]

/-- § 15 Abs. 5 Satz 1: Übernahme in eine andere Betriebsabteilung. -/
def CouncilProtection.transferToOtherDepartment (t : CouncilProtection) : Guard := .all [
  .fact "Beschäftigt in einer Betriebsabteilung, die stillgelegt wird" t.departmentClosure [transferSource],
  .fact "Person ist eine der in § 15 Abs. 1 bis 3a genannten Personen" t.protectedPerson [transferSource],
  .fact "Übernahme in eine andere Betriebsabteilung ist möglich" t.transferPossible [transferSource]]

/-- § 15 Abs. 5 Satz 2: Ist Übernahme nicht möglich, Absatz 4 sinngemäß. -/
def CouncilProtection.transferAbs4Fallback (t : CouncilProtection) : Guard := .all [
  .fact "Beschäftigt in einer Betriebsabteilung, die stillgelegt wird" t.departmentClosure [transferSource],
  .fact "Person ist eine der in § 15 Abs. 1 bis 3a genannten Personen" t.protectedPerson [transferSource],
  .deny (.fact "Übernahme in eine andere Betriebsabteilung ist möglich" t.transferPossible [transferSource]),
  .check "Absatz 4 sinngemäß: Kündigung frühestens zum Stillegungszeitpunkt" (t.closureTick ≤ t.terminationTick),
  .deny (.fact "Frühere Kündigung ist durch zwingende betriebliche Erfordernisse bedingt" t.compellingOperational [transferSource])]

def CouncilProtection.transferProtection (t : CouncilProtection) : Guard :=
  .any [t.transferToOtherDepartment, t.transferAbs4Fallback]

/-- § 16: Verweigerung der Weiterbeschäftigung binnen einer Woche nach Rechtskraft. -/
def CouncilProtection.newEmploymentProtection (t : CouncilProtection) : Guard := .all [
  .fact "Das Gericht stellt die Unwirksamkeit der Kündigung fest" t.courtFoundInvalid [newEmploymentSource],
  .fact "Die Person ist inzwischen ein neues Arbeitsverhältnis eingegangen" t.newEmployment [newEmploymentSource],
  .fact "Die Person ist eine der in § 15 Abs. 1 bis 3b genannten Personen" t.protectedPerson [newEmploymentSource],
  .check "Erklärung binnen einer Woche nach Rechtskraft (Erklärungs-Tick ≤ Rechtskraft-Tick + 7)" (withinOneWeek t.rechtskraftTick t.erklaerungTick)]

def CouncilProtection.findings (t : CouncilProtection) : List (Branch String) :=
  [⟨"kschg-14-organs-excluded", [organsSource], t.actor,
     "Die Vorschriften dieses Abschnitts gelten nicht (§ 14 Abs. 1)", t.organsExcluded, none⟩,
   ⟨"kschg-14-managing-directors-exception", [managingDirectorsSource], t.actor,
     "Die Vorschriften dieses Abschnitts finden mit Ausnahme des § 3 Anwendung (§ 14 Abs. 2)", t.managingDirectorException, none⟩,
   ⟨"kschg-15-council-member-during-term", [duringTermSource], t.actor,
     "Kündigung während der Amtszeit ist unzulässig (kein wichtiger Grund mit Zustimmung nach § 103 BetrVG) (§ 15 Abs. 1 Satz 1)", t.duringTermProtection, none⟩,
   ⟨"kschg-15-after-term-one-year", [afterTermSource], t.actor,
     "Kündigung nach Beendigung der Amtszeit ist innerhalb der Frist unzulässig (nur wichtiger Grund schließt den Schutz aus) (§ 15 Abs. 1 Satz 2)", t.afterTermProtection, none⟩,
   ⟨"kschg-15-personalrat", [personalratSource], t.actor,
     "Kündigung einer Personalvertretungsperson ist unzulässig (§ 15 Abs. 2)", t.personalratProtection, none⟩,
   ⟨"kschg-15-election-board-candidates", [electionBoardSource], t.actor,
     "Kündigung eines Wahlvorstandsmitglieds oder Wahlbewerbers ist unzulässig (§ 15 Abs. 3)", t.electionBoardProtection, none⟩,
   ⟨"kschg-15-inviter-protection", [inviterSource], t.actor,
     "Kündigung einer einladenden oder antragstellenden Person ist unzulässig (§ 15 Abs. 3a)", t.inviterProtection, none⟩,
   ⟨"kschg-15-preparatory-acts", [preparatorySource], t.actor,
     "Kündigung aus personen- oder verhaltensbedingten Gründen ist unzulässig (§ 15 Abs. 3b)", t.preparatoryProtection, none⟩,
   ⟨"kschg-15-closure-of-business", [closureSource], t.actor,
     "Kündigung bei Stilllegung des Betriebs ist frühestens zum Zeitpunkt der Stillegung zulässig (§ 15 Abs. 4)", t.closureProtection, none⟩,
   ⟨"kschg-15-transfer-other-department", [transferSource], t.actor,
     "Übernahme in eine andere Betriebsabteilung oder Anwendung des Absatzes 4 (§ 15 Abs. 5)", t.transferProtection, none⟩,
   ⟨"kschg-16-new-employment-one-week", [newEmploymentSource], t.actor,
     "Weiterbeschäftigung beim alten Arbeitgeber kann binnen einer Woche nach Rechtskraft verweigert werden (§ 16)", t.newEmploymentProtection, none⟩]

namespace Examples

def duringMember : CouncilProtection :=
  { actor := "Betriebsratsmitglied während der Amtszeit" }

def afterMember : CouncilProtection :=
  { actor := "Ehemaliges Betriebsratsmitglied mit neuem Arbeitsverhältnis"
    duringTerm := false, monthsSinceEnd := 12
    courtFoundInvalid := .yes, newEmployment := .yes, protectedPerson := .yes
    rechtskraftTick := 100, erklaerungTick := 107 }

def personalratMember : CouncilProtection :=
  { actor := "Personalratsmitglied während der Amtszeit", role := .personalrat }

def electionMemberPerson : CouncilProtection :=
  { actor := "Wahlvorstandsmitglied vor Bekanntgabe des Wahlergebnisses"
    role := .wahlvorstand, electionMember := .yes, beforeElectionResult := true }

def inviter : CouncilProtection :=
  { actor := "Einladende Person zu einer Betriebsversammlung"
    role := .einlader, inviterAct := .yes, listPosition := 6, beforeElectionResult := true }

def preparatoryPerson : CouncilProtection :=
  { actor := "Vorbereitende Person mit beglaubigter Erklärung"
    role := .vorbereiter, preparatoryAct := .yes, declarationMade := .yes
    personConductReason := .yes, monthsSinceDeclaration := 3, beforeInvitation := true }

def closureCase : CouncilProtection :=
  { actor := "Geschützte Person bei Stilllegung des Betriebs"
    memberKind := .no, businessClosure := .yes, protectedPerson := .yes, closureTick := 10, terminationTick := 12 }

def transferCase : CouncilProtection :=
  { actor := "Geschützte Person in stillzulegender Abteilung"
    memberKind := .no, departmentClosure := .yes, protectedPerson := .yes, transferPossible := .yes }

def organCase : CouncilProtection :=
  { actor := "Mitglied des gesetzlichen Vertretungsorgans"
    role := .organ, organMember := .yes, organContext := .yes }

def managingCase : CouncilProtection :=
  { actor := "Geschäftsführer mit Einstellungsbefugnis"
    role := .geschaeftsfuehrer, managingAuthority := .yes }

theorem month_and_week_limits :
    withinMonths 12 12 = true ∧ withinMonths 13 12 = false ∧
    withinMonths 6 6 = true ∧ withinMonths 7 6 = false ∧
    limitFor .bordvertretung = 6 ∧ limitFor .betriebsrat = 12 ∧
    limitFor .personalrat = 12 ∧ limitFor .wahlvorstand = 6 ∧
    isFirstSix 6 = true ∧ isFirstSix 7 = false ∧
    isFirstThree 3 = true ∧ isFirstThree 4 = false ∧
    withinOneWeek 100 107 = true ∧ withinOneWeek 100 108 = false := by decide

theorem organs_excluded_and_managing_directors_exception :
    organCase.organsExcluded.established ∧
    ({ organCase with organMember := .no } : CouncilProtection).organsExcluded.established false ∧
    managingCase.managingDirectorException.established ∧
    ({ managingCase with managingAuthority := .no } : CouncilProtection).managingDirectorException.established false := by decide

theorem during_term_needs_important_reason_and_consent :
    duringMember.duringTermProtection.established ∧
    ({ duringMember with importantReason := .yes } : CouncilProtection).duringTermProtection.established ∧
    ({ duringMember with importantReason := .yes, consentGivenOrReplaced := .yes } : CouncilProtection).duringTermProtection.established false ∧
    ({ duringMember with memberKind := .no } : CouncilProtection).duringTermProtection.established false ∧
    ({ duringMember with duringTerm := false } : CouncilProtection).duringTermProtection.established false := by decide

theorem after_term_within_one_year_and_bord_six_months :
    afterMember.afterTermProtection.established ∧
    ({ afterMember with monthsSinceEnd := 13 } : CouncilProtection).afterTermProtection.established false ∧
    ({ afterMember with role := .bordvertretung, monthsSinceEnd := 6 } : CouncilProtection).afterTermProtection.established ∧
    ({ afterMember with role := .bordvertretung, monthsSinceEnd := 7 } : CouncilProtection).afterTermProtection.established false ∧
    ({ afterMember with importantReason := .yes } : CouncilProtection).afterTermProtection.established false ∧
    ({ afterMember with courtEndedMembership := .yes } : CouncilProtection).afterTermProtection.established false := by decide

theorem personalrat_protection_during_and_after_term :
    personalratMember.personalratProtection.established ∧
    ({ personalratMember with importantReason := .yes, consentGivenOrReplaced := .yes } : CouncilProtection).personalratProtection.established false ∧
    ({ personalratMember with duringTerm := false, monthsSinceEnd := 12 } : CouncilProtection).personalratProtection.established ∧
    ({ personalratMember with duringTerm := false, monthsSinceEnd := 13 } : CouncilProtection).personalratProtection.established false ∧
    ({ personalratMember with duringTerm := false, monthsSinceEnd := 3, importantReason := .yes } : CouncilProtection).personalratProtection.established false ∧
    ({ personalratMember with memberKind := .no } : CouncilProtection).personalratProtection.established false := by decide

theorem election_board_protection_before_and_after_result :
    electionMemberPerson.electionBoardProtection.established ∧
    ({ electionMemberPerson with beforeElectionResult := false, monthsSinceElectionResult := 6 } : CouncilProtection).electionBoardProtection.established ∧
    ({ electionMemberPerson with beforeElectionResult := false, monthsSinceElectionResult := 7 } : CouncilProtection).electionBoardProtection.established false ∧
    ({ electionMemberPerson with importantReason := .yes, consentGivenOrReplaced := .yes } : CouncilProtection).electionBoardProtection.established false ∧
    ({ electionMemberPerson with beforeElectionResult := false, monthsSinceElectionResult := 2, importantReason := .yes } : CouncilProtection).electionBoardProtection.established false ∧
    ({ electionMemberPerson with beforeElectionResult := false, monthsSinceElectionResult := 2, courtReplacedElectionBoard := .yes } : CouncilProtection).electionBoardProtection.established false := by decide

theorem inviter_protection_first_six_first_three_and_not_elected_three_months :
    inviter.inviterProtection.established ∧
    ({ inviter with listPosition := 7 } : CouncilProtection).inviterProtection.established false ∧
    ({ inviter with role := .antragsteller, listPosition := 3 } : CouncilProtection).inviterProtection.established ∧
    ({ inviter with role := .antragsteller, listPosition := 4 } : CouncilProtection).inviterProtection.established false ∧
    ({ inviter with beforeElectionResult := false, electionHeld := .no, monthsSinceInvitation := 3 } : CouncilProtection).inviterProtection.established ∧
    ({ inviter with beforeElectionResult := false, electionHeld := .no, monthsSinceInvitation := 4 } : CouncilProtection).inviterProtection.established false ∧
    ({ inviter with importantReason := .yes } : CouncilProtection).inviterProtection.established false := by decide

theorem preparatory_acts_protection :
    preparatoryPerson.preparatoryProtection.established ∧
    ({ preparatoryPerson with declarationMade := .no } : CouncilProtection).preparatoryProtection.established false ∧
    ({ preparatoryPerson with monthsSinceDeclaration := 4 } : CouncilProtection).preparatoryProtection.established false ∧
    ({ preparatoryPerson with importantReason := .yes } : CouncilProtection).preparatoryProtection.established false ∧
    ({ preparatoryPerson with personConductReason := .no } : CouncilProtection).preparatoryProtection.established false := by decide

theorem closure_and_transfer_protection :
    closureCase.closureProtection.established ∧
    ({ closureCase with compellingOperational := .yes } : CouncilProtection).closureProtection.established false ∧
    ({ closureCase with terminationTick := 9 } : CouncilProtection).closureProtection.established false ∧
    transferCase.transferProtection.established ∧
    ({ transferCase with transferPossible := .no, compellingOperational := .yes } : CouncilProtection).transferProtection.established false ∧
    ({ transferCase with transferPossible := .no, compellingOperational := .no, closureTick := 10, terminationTick := 9 } : CouncilProtection).transferProtection.established false ∧
    ({ transferCase with transferPossible := .no, compellingOperational := .no, closureTick := 10, terminationTick := 10 } : CouncilProtection).transferProtection.established := by decide

theorem new_employment_refusal_within_one_week :
    afterMember.newEmploymentProtection.established ∧
    ({ afterMember with erklaerungTick := 108 } : CouncilProtection).newEmploymentProtection.established false ∧
    ({ afterMember with newEmployment := .no } : CouncilProtection).newEmploymentProtection.established false ∧
    ({ afterMember with courtFoundInvalid := .no } : CouncilProtection).newEmploymentProtection.established false := by decide

private def demo (id description : String) (t : CouncilProtection) : PackageCase :=
  ⟨"kschg-" ++ id, description, t.findings, none, [],
    ["Rollenzugehörigkeit, wichtiger Grund, Zustimmung oder gerichtliche Ersetzung sowie die übrigen gesetzlichen Voraussetzungen sind als Evidence-Eingaben festgestellt; Monatsangaben und Wochen-Ticks sind abstrakte Nat-Zahlen ohne Kalenderumrechnung."]⟩

def cases : List PackageCase := [
  demo "15-1-during-term" "Mitglied eines Betriebsrats während der Amtszeit, Kündigung ohne wichtigen Grund und Zustimmung." duringMember,
  demo "15-1-after-term-and-16" "Ehemaliges Betriebsratsmitglied zwölf Monate nach Amtszeitende; Gericht stellt Unwirksamkeit fest, neues Arbeitsverhältnis besteht und die Erklärung erfolgt binnen einer Woche nach Rechtskraft." afterMember,
  demo "15-2-personalrat" "Mitglied einer Personalvertretung während der Amtszeit." personalratMember,
  demo "15-3-election-board" "Mitglied eines Wahlvorstands vor Bekanntgabe des Wahlergebnisses." electionMemberPerson,
  demo "15-3a-inviter" "Sechste in der Einladung aufgeführte Person vor Bekanntgabe des Wahlergebnisses." inviter,
  demo "15-3b-preparatory" "Vorbereitungshandlungen mit öffentlich beglaubigter Erklärung, drei Monate nach Abgabe." preparatoryPerson,
  demo "15-4-closure" "Stilllegung des Betriebs, Kündigung zum Stillegungszeitpunkt." closureCase,
  demo "15-5-transfer" "Beschäftigung in einer stillzulegenden Abteilung mit Übernahmemöglichkeit in eine andere Abteilung." transferCase,
  demo "14-1-organs" "Mitglied des zur gesetzlichen Vertretung berufenen Organs einer juristischen Person." organCase,
  demo "14-2-managing-director" "Geschäftsführer mit Befugnis zur selbständigen Einstellung oder Entlassung." managingCase
]

end Examples

def package : Package := ⟨"works-council-protection", "Allgemeiner Kündigungsschutz für Organe, leitende Angestellte und Betriebsverfassungsorgane nach §§ 14 bis 16 KSchG", Examples.cases⟩

end GermanLegalLean.KSchG.WorksCouncilProtection
