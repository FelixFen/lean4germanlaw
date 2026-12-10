import GermanLegalLean.Statutes.BGB.InheritanceContractWithdrawal

namespace GermanLegalLean.BGB.ReciprocalInheritanceContracts

open InheritanceContractChallenge (strictlyAfter)
open InheritanceContractDispositions (ReviewedContract)
open InheritanceContractWithdrawal (PersonalNotice Reservation RightCase)
open JointTestamentForms (Originator)
open PerformanceBreach (Occurrence)
open TestamentaryDesignations (Will)

abbrev nullitySource := "bgb.2298.1.1.nullity-of-one-reciprocal-contractual-disposition-affects-entire-contract"
abbrev withdrawalSource := "bgb.2298.2.1.one-reserved-withdrawal-cancels-entire-reciprocal-contract"
abbrev expirySource := "bgb.2298.2.2.reserved-withdrawal-right-expires-at-death-of-other-party"
abbrev disclaimerSource := "bgb.2298.2.3.survivor-can-cancel-own-disposition-by-will-after-disclaimer"
abbrev contrarySource := "bgb.2298.3.1.contrary-joint-intent-displaces-the-specified-defaults"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def emit (id subject outcome source : String) (guard : Guard) (t : Option Tick := none) : Branch String :=
  ⟨id,[source],subject,outcome,guard,if guard.established then t else none⟩

structure Pair where
  contract : ReviewedContract
  first : InheritanceContractDispositions.Disposition
  second : InheritanceContractDispositions.Disposition
  deriving Repr

def Pair.side (p : Pair) : Originator → InheritanceContractDispositions.Disposition
  | .first => p.first
  | .second => p.second

def Pair.bound (p : Pair) (source : String) : Guard := .all [
  p.first.contractual p.contract source,p.second.contractual p.contract source,
  .check "Zwei verschiedene vertragsmäßige Verfügungen stammen jeweils von der bezeichneten Seite desselben Erbvertrags"
    (p.first.declarant == p.contract.document.first.person && p.second.declarant == p.contract.document.second.person &&
      p.first.clause != p.second.clause)]

inductive DefaultRule where
  | consequenceOfNullity | extentOfWithdrawal | expiryAtDeath
  deriving BEq, Repr

structure CommonIntent where
  contract : String
  firstClause : String
  secondClause : String
  concernedRule : DefaultRule
  bothIntendedAnotherConsequence : Evidence := .unknown
  deriving Repr

def CommonIntent.displaces (f : CommonIntent) (p : Pair) (rule : DefaultRule) : Guard :=
  if f.contract != p.contract.document.id || f.firstClause != p.first.clause || f.secondClause != p.second.clause ||
      f.concernedRule != rule then gap contrarySource "Abweichender übereinstimmender Wille zu gerade dieser gesetzlichen Folge ist dem Vertragspaar zugeordnet"
  else fact contrarySource "Ein anderer Wille beider Vertragschließenden zur genau geprüften gesetzlichen Folge ist anzunehmen"
    f.bothIntendedAnotherConsequence

private def onDefault (intent : Option CommonIntent) (p : Pair) (rule : DefaultRule) : Guard :=
  .deny (intent.elim (gap contrarySource "Abweichender beiderseitiger Wille ist für diese eine gesetzliche Wirkung eigens geprüft")
    (·.displaces p rule))

structure NullDisposition where
  contract : String
  clause : String
  author : Originator
  determination : Occurrence
  legallyVoidInTheSpecificExtent : Evidence := .unknown
  deriving Repr

def NullDisposition.candidate (n : NullDisposition) (p : Pair) : Guard := .all [p.bound nullitySource,
  .check "Beurteilte Nichtigkeit betrifft genau eine der konkret bezeichneten gegenseitigen Vertragsverfügungen"
    (n.contract == p.contract.document.id && n.clause == (p.side n.author).clause && !n.determination.name.isEmpty),
  n.determination.observed p.contract.document.asOf "Nichtigkeitsbefund ist dieser Vertragsverfügung zeitlich zugeordnet" [nullitySource],
  .check "Die Prüfung liegt beim oder nach dem Zustandekommen des untersuchten Vertrags"
    (p.contract.document.concluded.atTime ≤ n.determination.atTime),
  fact nullitySource "Die konkret bezeichnete vertragsmäßige Verfügung ist im rechtlich erheblichen Umfang nichtig" n.legallyVoidInTheSpecificExtent]

def NullDisposition.affectsWhole (n : NullDisposition) (p : Pair) (i : Option CommonIntent) : Guard :=
  .all [n.candidate p,onDefault i p .consequenceOfNullity]

def NullDisposition.findings (n : NullDisposition) (p : Pair) (i : Option CommonIntent) : List (Branch String) :=
  let subject := p.contract.document.id
  [emit "2298-nullity-of-one-disposition-makes-the-whole-contract-ineffective" subject
    "Die konkret festgestellte Nichtigkeit führt zur Unwirksamkeit des ganzen beiderseitigen Erbvertrags. Der Zeitwert bezeichnet die Feststellung."
    nullitySource (n.affectsWhole p i) (some n.determination.atTime),
   emit "2298-one-nullity-does-not-trigger-the-default-because-of-a-different-common-intent" subject
    "Die beiderseits abweichende Bestimmung verdrängt die gesetzliche Unwirksamkeit des ganzen Erbvertrags in diesem Fall."
    contrarySource (.all [n.candidate p,.deny (onDefault i p .consequenceOfNullity)])]

structure EffectiveWithdrawal where
  caseInfo : RightCase
  reservation : Reservation
  notice : PersonalNotice
  deriving Repr

def EffectiveWithdrawal.candidate (w : EffectiveWithdrawal) (p : Pair) : Guard :=
  let right := w.caseInfo.agreement.document
  let checked := p.contract.document
  .all [p.bound withdrawalSource,
  .check "Der vorbehaltene Rücktritt betrifft exakt die Urkunde, den Abschluss und die beiden ursprünglichen Vertragsparteien"
    (right.id == checked.id && right.caseId == checked.caseId && right.asOf == checked.asOf &&
      right.concluded.name == checked.concluded.name && right.concluded.atTime == checked.concluded.atTime &&
      right.first.person == checked.first.person && right.second.person == checked.second.person &&
      w.caseInfo.testator == (p.contract.party w.caseInfo.actor).person),
  match w.caseInfo.target with
  | .entireContract => w.notice.effective w.caseInfo (.retained w.reservation)
  | .singleDisposition d => .all [
      .check "Bezeichnete Vertragsverfügung gehört zur konkret zurücktretenden Vertragspartei"
        (d.clause == (p.side w.caseInfo.actor).clause),
      w.notice.effective w.caseInfo (.retained w.reservation)]]

def EffectiveWithdrawal.cancelsWhole (w : EffectiveWithdrawal) (p : Pair) (i : Option CommonIntent) : Guard :=
  .all [w.candidate p,onDefault i p .extentOfWithdrawal]

def EffectiveWithdrawal.findings (w : EffectiveWithdrawal) (p : Pair) (i : Option CommonIntent) : List (Branch String) :=
  let subject := p.contract.document.id
  [emit "2298-the-effectively-exercised-reservation-cancels-the-entire-bilateral-contract" subject
    "Der konkret wirksame vorbehaltene Rücktritt hebt den ganzen beiderseitigen Erbvertrag auf."
    withdrawalSource (w.cancelsWhole p i) (some w.caseInfo.appliesAt),
   emit "2298-the-different-common-intent-displaces-whole-contractual-cancellation" subject
    "Für den konkreten Rücktritt verdrängt der abweichende Wille die gesetzliche Aufhebung des ganzen beiderseitigen Erbvertrags."
    contrarySource (.all [w.candidate p,.deny (onDefault i p .extentOfWithdrawal)])]

structure Survivor where
  party : Originator
  other : String
  death : Occurrence
  survived : Evidence := .unknown
  recordedReservation : String
  reservationForThisPairAndParty : Evidence := .unknown
  deriving Repr

def Survivor.bound (s : Survivor) (p : Pair) : Guard :=
  let c := p.contract.document
  .all [p.bound expirySource,
    .check "Die beiderseitige Vertragsurkunde und der Tod der jeweils anderen Vertragspartei sind bezeichnet"
      (s.other == (p.contract.party s.party.other).person && !s.recordedReservation.isEmpty && !s.death.name.isEmpty),
    s.death.observed c.asOf "Tatsächlicher Tod der anderen Vertragspartei" [expirySource],
    if s.death.name == c.concluded.name && s.death.established == .yes && c.concluded.established == .yes then
      fact expirySource "Vertragsschluss und bestätigter Tod teilen widersprüchlich dieselbe Ereigniskennung" .disputed
    else strictlyAfter s.death.atTime c.concluded.atTime expirySource,
    fact expirySource "Die konkret handelnde Vertragspartei lebt nach dem Tod der anderen fort" s.survived,
    fact expirySource "Der gegenseitige Erbvertrag enthält den konkret beurteilten Rücktrittsvorbehalt für die überlebende Partei"
      s.reservationForThisPairAndParty]

def Survivor.rightExpired (s : Survivor) (p : Pair) (i : Option CommonIntent) : Guard :=
  .all [s.bound p,onDefault i p .expiryAtDeath]

structure Disclaimer where
  contract : String
  receivedClause : String
  donor : String
  survivor : String
  chosen : Occurrence
  exactlyTheOtherContractingPartysBenefit : Evidence := .unknown
  legallyEffectiveDisclaimer : Evidence := .unknown
  deriving Repr

def Disclaimer.permitsOwnCancellation (d : Disclaimer) (s : Survivor) (p : Pair) : Guard :=
  let c := p.contract.document
  .all [s.bound p,
    .check "Ausschlagung betrifft die eindeutig zugeordnete Vertragszuwendung der anderen Partei an den Überlebenden"
      (d.contract == c.id && d.receivedClause == (p.side s.party.other).clause && d.donor == s.other &&
        d.survivor == (p.contract.party s.party).person && !d.chosen.name.isEmpty && d.chosen.name != s.death.name &&
        d.chosen.name != c.concluded.name),
    d.chosen.observed c.asOf "Ausschlagung der konkret bezeichneten Zuwendung ist festgestellt" [disclaimerSource],
    strictlyAfter d.chosen.atTime s.death.atTime disclaimerSource,
    fact disclaimerSource "Genau die dem Überlebenden durch den Erbvertrag zugewendete Rechtsposition wurde ausgeschlagen"
      d.exactlyTheOtherContractingPartysBenefit,
    fact disclaimerSource "Die Ausschlagung ist für diese konkret bezeichnete Rechtsposition wirksam" d.legallyEffectiveDisclaimer]

structure SurvivorTestament where
  document : Will
  event : String
  cancelledClause : String
  legallySufficientTestament : Evidence := .unknown
  explicitlyCancelsThisOwnDisposition : Evidence := .unknown
  deriving Repr

def SurvivorTestament.cancels (w : SurvivorTestament) (d : Disclaimer) (s : Survivor) (p : Pair) : Guard :=
  let c := p.contract.document
  .all [d.permitsOwnCancellation s p,w.document.guard [disclaimerSource],
    .check "Die bezeichnete spätere Urkunde ist das Testament des Überlebenden zu genau seiner eigenen Verfügung"
      (w.document.id != c.id && w.document.review.caseId == c.caseId && w.document.review.asOf == c.asOf &&
        w.document.testator == (p.contract.party s.party).person && w.cancelledClause == (p.side s.party).clause && !w.event.isEmpty),
    if w.event == d.chosen.name || w.event == s.death.name || w.event == c.concluded.name then
      fact disclaimerSource "Das später errichtete Testament benutzt die Kennung eines nachweislich anderen Ereignisses" .disputed
    else .top,
    (match w.document.executed.time with
     | some t => strictlyAfter t d.chosen.atTime disclaimerSource
     | none => gap disclaimerSource "Die testamentarische Aufhebung ist zeitlich zur wirksamen Ausschlagung zugeordnet"),
    fact disclaimerSource "Form und Testierfähigkeit sind für das konkret bezeichnete spätere Testament rechtlich geprüft" w.legallySufficientTestament,
    fact disclaimerSource "Genau die eigene bezeichnete Vertragsverfügung des Überlebenden wird testamentarisch aufgehoben"
      w.explicitlyCancelsThisOwnDisposition]

def Survivor.findings (s : Survivor) (p : Pair) (i : Option CommonIntent) (d : Option Disclaimer := none)
    (w : Option SurvivorTestament := none) : List (Branch String) :=
  let subject := p.contract.document.id ++ " · " ++ (p.contract.party s.party).person ++ " · " ++ (p.side s.party).clause
  [emit "2298-the-reserved-withdrawal-right-expires-on-death-of-the-other-contracting-party" subject
    "Das vorbehaltene Rücktrittsrecht erlischt beim festgestellten Tod der anderen Vertragspartei."
    expirySource (s.rightExpired p i) (some s.death.atTime),
   emit "2298-the-different-common-intent-displaces-death-related-expiry" subject
    "Für den konkret bezeichneten Rücktrittsvorbehalt verdrängt der abweichende Wille die gesetzliche Erlöschensfolge beim Tod."
    contrarySource (.all [s.bound p,.deny (onDefault i p .expiryAtDeath)]),
   emit "2298-effective-disclaimer-allows-survivors-own-testamentary-cancellation" subject
    "Die wirksame Ausschlagung eröffnet dem Überlebenden die testamentarische Aufhebung seiner genau bezeichneten eigenen Verfügung."
    disclaimerSource (d.elim (.all [s.bound p,gap disclaimerSource "Wirksame Ausschlagung der konkret zugewendeten Rechtsposition ist geklärt"])
      (·.permitsOwnCancellation s p)) (d.map (·.chosen.atTime)),
   emit "2298-the-survivor-has-exercised-the-permission-by-that-later-will" subject
    "Der Überlebende hat die konkrete Aufhebung nach wirksamer Ausschlagung testamentarisch ausgeübt."
    disclaimerSource (match d,w with
      | some choice,some will => will.cancels choice s p
      | _,_ => .all [s.bound p,gap disclaimerSource "Ausschlagung und eigene testamentarische Aufhebung sind noch zugeordnet"])
      (w.bind (·.document.executed.time))]

namespace Examples

open InheritanceContractChallenge.Examples (syntheticAttempt)
open InheritanceAcceptance (Observed)

private def original := (syntheticAttempt 185 199 200 995).matter
private def old := original.agreement.document
private def a := {original.disposition with clause := "Klausel E11 zugunsten der anderen Erblasserin",kind := .heirAppointment}
private def b : InheritanceContractDispositions.Disposition :=
  ⟨old.id,"Klausel E12 zugunsten der anderen Erblasserin",.second,old.second.person,.heirAppointment,.contractual .yes,.yes⟩
private def pair : Pair := ⟨original.agreement,a,b⟩
private def onlyOneSide : Pair := {pair with second.mode := .unilateral}
private def nullity : NullDisposition := ⟨old.id,b.clause,.second,⟨"Konkrete Feststellung N77",700,.yes⟩,.yes⟩
private def assessedIntent (r : DefaultRule) (other : Evidence) : CommonIntent := ⟨old.id,a.clause,b.clause,r,other⟩
private def noOtherIntent (rule : DefaultRule) : Option CommonIntent := some (assessedIntent rule .no)
private def otherIntent (rule : DefaultRule) : Option CommonIntent := some (assessedIntent rule .yes)
private def reserved : Reservation := ⟨old.id,"Vorbehalt V7",.yes⟩
private def withdrawalRight : RightCase := ⟨original.agreement,.first,.singleDisposition a,450,.yes⟩
private def notice : PersonalNotice := ⟨old.first.person,⟨"Rücktritt persönlich K56",440,.yes⟩,.yes,.yes,.yes,
  {jointNotarialRecording := .yes,judicialSettlement := .no},.yes,
  .separatelyExamined "Rücktritt persönlich K56" old.second.person ⟨"Zugang K57",450,.yes⟩ .yes,.yes⟩
private def withdrawal : EffectiveWithdrawal := ⟨withdrawalRight,reserved,notice⟩
private def remains : Survivor := ⟨.first,old.second.person,⟨"Erbfall der anderen Erblasserin T59",680,.yes⟩,.yes,"Vorbehalt V7",.yes⟩
private def disclaimer : Disclaimer := ⟨old.id,b.clause,old.second.person,old.first.person,
  ⟨"Wirksame Ausschlagung A99",760,.yes⟩,.yes,.yes⟩
private def will : SurvivorTestament := ⟨⟨⟨old.caseId,"Nach dem Todesfall erklärte eigene Aufhebung",old.asOf,.yes⟩,
  "Testament P3",old.first.person,Observed.at 900⟩,"Aufhebung eigener Klausel P5",a.clause,.yes,.yes⟩
private def unresolved (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 22000
set_option maxHeartbeats 45500000

theorem exact_nullity_has_whole_contract_effect_only_in_the_reciprocal_covered_default :
    (nullity.affectsWhole pair (noOtherIntent .consequenceOfNullity)).established &&
    (nullity.affectsWhole onlyOneSide (noOtherIntent .consequenceOfNullity)).established false &&
    (nullity.affectsWhole pair (otherIntent .consequenceOfNullity)).established false &&
    unresolved (nullity.affectsWhole pair (noOtherIntent .expiryAtDeath)) &&
    ({nullity with clause := "Unabhängige andere Anordnung"}.candidate pair).established false := by decide

theorem whole_contract_withdrawal_needs_a_valid_exercise_and_is_separately_subject_to_joint_intent :
    (withdrawal.cancelsWhole pair (noOtherIntent .extentOfWithdrawal)).established &&
    (withdrawal.cancelsWhole onlyOneSide (noOtherIntent .extentOfWithdrawal)).established false &&
    (withdrawal.cancelsWhole pair (otherIntent .extentOfWithdrawal)).established false &&
    ({withdrawal with notice.personallyDeclared := .no}.candidate pair).established false &&
    (withdrawal.candidate {pair with contract := .legallyAssessed {old with concluded.atTime := 310} .yes}).established false &&
    unresolved (withdrawal.cancelsWhole pair none) := by decide

theorem death_and_disclaimer_have_different_requirements_and_the_survivors_testament_is_another_act :
    (remains.rightExpired pair (noOtherIntent .expiryAtDeath)).established &&
    (remains.rightExpired pair (otherIntent .expiryAtDeath)).established false &&
    (disclaimer.permitsOwnCancellation remains pair).established &&
    ({disclaimer with receivedClause := a.clause}.permitsOwnCancellation remains pair).established false &&
    (will.cancels disclaimer remains pair).established &&
    ({will with cancelledClause := b.clause}.cancels disclaimer remains pair).established false &&
    unresolved (will.cancels {disclaimer with legallyEffectiveDisclaimer := .unknown} remains pair) := by decide

private def row (id description : String) (results : List (Branch String)) : PackageCase :=
  ⟨"ICB-" ++ id,description,results,some old.asOf,[],
    ["Die konkret beiderseitigen Vertragsverfügungen und die jeweils beurteilte gesetzliche Folge werden einzeln zugeordnet."]⟩

def cases : List PackageCase := [
  row "NULLITY-WHOLE-CONTRACT" "Die ausdrücklich bezeichnete zweite vertragsmäßige Verfügung ist nichtig. Für die beiderseitigen Anordnungen gilt die gesetzliche Folge."
    (nullity.findings pair (noOtherIntent .consequenceOfNullity)),
  row "ONLY-ONE-CONTRACTUAL-SIDE" "Die zweite bezeichnete Anordnung wurde einseitig getroffen."
    (nullity.findings onlyOneSide (noOtherIntent .consequenceOfNullity)),
  row "OTHER-INTENT-FOR-NULLITY" "Die Vertragsparteien haben von der gesetzlichen Folge für die Nichtigkeit genau dieser Verfügung ausdrücklich abgewichen."
    (nullity.findings pair (otherIntent .consequenceOfNullity)),
  row "VALID-RESERVED-WITHDRAWAL" "Der im beiderseitigen Vertrag vorbehaltene Rücktritt ist ausgeübt und hebt den ganzen Erbvertrag auf."
    (withdrawal.findings pair (noOtherIntent .extentOfWithdrawal)),
  row "OTHER-INTENT-FOR-WITHDRAWAL" "Der abweichende übereinstimmende Wille schließt bei diesem wirksamen Rücktritt die gesetzliche Aufhebung des ganzen Vertrags aus."
    (withdrawal.findings pair (otherIntent .extentOfWithdrawal)),
  row "OTHER-DIES-AND-EXPIRY" "Nach dem festgestellten Tod der anderen Partei erlischt das vorbehaltene Rücktrittsrecht; eine Ausschlagung ist noch offen."
    (remains.findings pair (noOtherIntent .expiryAtDeath)),
  row "DEATH-AND-OTHER-INTENT" "Die Parteien haben für den im Vertrag vorbehaltenen Rücktritt beim Tod der anderen Vertragspartei eine entgegenstehende Regelung getroffen."
    (remains.findings pair (otherIntent .expiryAtDeath)),
  row "DISCLAIMER-AND-LATER-WILL" "Der Überlebende schlägt genau das vertraglich Zugewendete wirksam aus und hebt seine eigene Verfügung später persönlich testamentarisch auf."
    (remains.findings pair (noOtherIntent .expiryAtDeath) (some disclaimer) (some will)),
  row "DIFFERENT-BENEFIT-DISCLAIMED" "Ausschlagung bezieht sich auf eine ausdrücklich andere, vom Erbvertrag unabhängige Zuwendung."
    (remains.findings pair (noOtherIntent .expiryAtDeath) (some {disclaimer with receivedClause := "Andere Zuwendung"}) (some will)),
  row "DISCLAIMER-WITHOUT-LATER-EXERCISE" "Ausschlagung und Aufhebungsbefugnis sind belegt. Eine spätere Ausübung durch Testament ist noch nicht belegt."
    (remains.findings pair (noOtherIntent .expiryAtDeath) (some disclaimer) none)]

end Examples

def package : Package := ⟨"reciprocal-inheritance-contracts",
  "Nichtigkeit, Rücktritt und Ausschlagung bei beiderseitigen Erbverträgen nach § 2298 BGB",Examples.cases⟩

end GermanLegalLean.BGB.ReciprocalInheritanceContracts
