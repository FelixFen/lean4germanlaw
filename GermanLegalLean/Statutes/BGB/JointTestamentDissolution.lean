import GermanLegalLean.Statutes.BGB.JointTestamentForms
import GermanLegalLean.Statutes.BGB.TestamentaryConditionsAndStatus

namespace GermanLegalLean.BGB.JointTestamentDissolution

open InheritanceAcceptance (Observed)
open JointTestamentForms (JointInstrument JointHandwritten JointEmergency Originator)
open TestamentaryConditionsAndStatus
open TestamentaryDesignations (Gift Will)

abbrev entireSource := "bgb.2268.1.1.entire-joint-will-affected-by-statutory-marital-breakdown"
abbrev retainedSource := "bgb.2268.2.1.part-preserved-if-hypothetically-intended-despite-statutory-marital-breakdown"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def emit (id subject outcome source : String) (g : Guard) (t : Tick) : Branch String :=
  ⟨id,[source],subject,outcome,g,if g.established then some t else none⟩

inductive InitialForm where
  | holographic (facts : JointHandwritten)
  | emergency (facts : JointEmergency)
  | separatelyChecked (joint : JointInstrument) (metOtherConditionsOfThisJointWill : Evidence)
  deriving Repr

def InitialForm.instrument : InitialForm → JointInstrument
  | .holographic f => f.joint
  | .emergency f => f.joint
  | .separatelyChecked j _ => j

def InitialForm.requirements : InitialForm → Guard
  | .holographic f => f.sufficient
  | .emergency f => f.sufficient
  | .separatelyChecked j met => .all [j.qualified entireSource,
      fact entireSource "Die übrigen Errichtungsanforderungen sind für genau dieses gemeinschaftliche Testament rechtlich geprüft" met]

inductive Breakdown
  | dissolved (event : Relationship.Dissolution)
  | divorce (facts : Relationship.Track)
  | annulment (facts : Relationship.Track)
  | noneAfterReview | unknown | disputed
  deriving Repr

def Breakdown.cause? : Breakdown → Option Relationship.Cause
  | .dissolved _ => some .dissolvedMarriage
  | .divorce _ => some .pendingDivorce
  | .annulment _ => some .pendingAnnulment
  | _ => none

inductive BreakdownReference where
  | dissolutionAt (time : Tick)
  | pendingCase (proceeding : String)
  deriving BEq, Repr

def Breakdown.reference? : Breakdown → Option BreakdownReference
  | .dissolved event => event.effective.time.map .dissolutionAt
  | .divorce facts | .annulment facts => some (.pendingCase facts.proceeding)
  | _ => none

structure Review where
  original : InitialForm
  deceasedFirst : Originator
  opening : Gift
  breakdown : Breakdown := .unknown
  firstDeathOfThisCoupleIsEstablished : Evidence := .unknown
  deriving Repr

def Review.instrument (r : Review) : JointInstrument := r.original.instrument
def Review.deceased (r : Review) : Will := (r.instrument.part r.deceasedFirst).will
def Review.other (r : Review) : Will := (r.instrument.part r.deceasedFirst.other).will

def Review.bound (r : Review) (source : String) : Guard :=
  .all [r.original.requirements,
    r.instrument.sameSubmission r.opening.will (r.instrument.part r.deceasedFirst) source,
    .check "Der konkret bezeichnete erste Todesfall liegt bis zum Bewertungszeitpunkt" (r.opening.deathAt ≤ r.instrument.asOf),
    fact source "Der Tod der erfassten testierenden Person ist ausdrücklich festgestellt" r.opening.deathEstablished,
    fact source "Der eröffnende Erbfall ist der erste festgestellte Todesfall des konkret beteiligten Paars"
      r.firstDeathOfThisCoupleIsEstablished,
    match r.deceased.executed.time,r.other.executed.time with
    | some first,some second =>
      let time := max first second
      if time == r.opening.deathAt then gap source "Gemeinschaftliche Errichtung und Tod sind bei derselben Zeitmarke rechtlich geordnet"
      else .check "Beide persönlichen Beiträge liegen vor dem ersten geprüften Erbfall" (time < r.opening.deathAt)
    | _,_ => gap source "Beide persönlichen Errichtungsbeiträge sind dem Erbfall zeitlich zugeordnet"]

private def Review.maritalRegime (r : Review) : Guard := match r.instrument.couple with
  | .spouses _ => r.instrument.married
  | .registeredPartners _ =>
    gap entireSource "Die entsprechende Anwendung auf eine Lebenspartnerschaft braucht die gesonderte Prüfung ihres Auflösungs- oder Antragsregimes"
  | .other => .bottom
  | .unknown => gap entireSource "Die konkret betroffene Rechtsform des Paars und ihr Auflösungsregime sind bestimmt"
  | .disputed => fact entireSource "Rechtsform des Paars oder anwendbares Auflösungsregime ist streitig" .disputed

private def Review.dissolvedBeforeDeath (r : Review) (event : Relationship.Dissolution) : Guard :=
  let source := Relationship.Cause.source .dissolvedMarriage
  .all [.check "Die Eheauflösung ist genau diesen beiden Testierenden zugeordnet"
      (event.relation == r.instrument.relation &&
        ((event.testator == r.deceased.testator && event.partner == r.other.testator) ||
          (event.testator == r.other.testator && event.partner == r.deceased.testator))),
    event.effective.byTime "Die Auflösung derselben Ehe ist als wirksames Ereignis belegt" r.instrument.asOf [source],
    fact source "Das konkrete Ereignis ist als rechtlich einschlägige Eheauflösung bestimmt"
      event.legalDissolutionOfThisRelationship,
    match event.effective.time,r.deceased.executed.time,r.other.executed.time with
    | some dissolved,some first,some second =>
      if dissolved == r.opening.deathAt || dissolved == max first second then
        gap source "Die Eheauflösung ist am selben Zeitmarker gegenüber Errichtung oder Tod noch nicht geordnet"
      else if dissolved < max first second && event.effective.occurred == .yes then
        fact source "Belegte Auflösung derselben Ehe liegt vor dem Abschluss der gemeinsamen Errichtung, obwohl ihr Fortbestand zur Errichtung festgestellt ist"
          .disputed
      else .check "Wirksame Auflösung folgte der Errichtung und ging dem geprüften Tod voraus"
        (max first second < dissolved && dissolved < r.opening.deathAt)
    | _,_,_ => gap source "Errichtung, Auflösung und Tod sind zeitlich konkret zugeordnet"]

private def Review.proceeding (r : Review) (track : Relationship.Track) (cause : Relationship.Cause) : Guard :=
  let basis : Relationship.Facts :=
    {gift := r.opening,relationId := r.instrument.relation,partner := r.other.testator,relationship := .spouse}
  basis.proceeding track cause

def Review.generalEffect (r : Review) : Guard := .all [r.bound entireSource,r.maritalRegime,
  match r.breakdown with
  | .dissolved event => r.dissolvedBeforeDeath event
  | .divorce ongoing => r.proceeding ongoing .pendingDivorce
  | .annulment ongoing => r.proceeding ongoing .pendingAnnulment
  | .noneAfterReview => .bottom
  | .unknown => gap entireSource "Einer der gesetzlich bezeichneten Fälle von Auflösung, Scheidung oder Eheaufhebung ist festgestellt"
  | .disputed => fact entireSource "Einschlägige Eheauflösung oder Antragslage ist streitig" .disputed]

structure DispositionRef where
  testament : String
  disposition : String
  author : String
  belongsToThisJointWill : Evidence := .unknown
  deriving Repr

def DispositionRef.bound (d : DispositionRef) (r : Review) : Guard := .all [
  .check "Geprüfte Verfügung und Urheber gehören zum konkret bezeichneten gemeinschaftlichen Testament"
    (d.testament == r.instrument.subject && !d.disposition.isEmpty &&
      (d.author == r.deceased.testator || d.author == r.other.testator)),
  fact retainedSource "Gerade diese einzelne Verfügung ist im gemeinschaftlichen Testament enthalten" d.belongsToThisJointWill]

structure IntentionEvidence where
  relation : String
  testament : String
  author : String
  disposition : String
  cause : Relationship.Cause
  situation : BreakdownReference
  wouldMakeThisDispositionDespiteThisBreakdown : Evidence := .unknown
  deriving Repr

structure ContentReview where
  case : Review
  dispositions : List DispositionRef
  entireDispositionInventoryExamined : Evidence := .unknown
  intention : List IntentionEvidence
  deriving Repr

def ContentReview.intentionMatchesCase (p : ContentReview) (e : IntentionEvidence) : Bool :=
  let r := p.case
  e.relation == r.instrument.relation && e.testament == r.instrument.subject && !e.disposition.isEmpty &&
    (e.author == r.deceased.testator || e.author == r.other.testator) &&
    r.breakdown.cause? == some e.cause && r.breakdown.reference? == some e.situation

def ContentReview.wouldKeep (p : ContentReview) (d : DispositionRef) : Guard :=
  let r := p.case
  .all [d.bound r,
    match r.breakdown.cause?,r.breakdown.reference? with
    | some _,some _ =>
      let assessed := p.intention.filter fun e =>
        p.intentionMatchesCase e && e.author == d.author && e.disposition == d.disposition
      let decisions := assessed.map (·.wouldMakeThisDispositionDespiteThisBreakdown)
      let holds := decisions.contains .yes
      let fails := decisions.contains .no
      let result := if decisions.contains .disputed || (holds && fails) then Evidence.disputed
        else if holds then .yes else if fails then .no else .unknown
      fact retainedSource "Die konkret testierende Person hätte dieselbe Verfügung auch bei genau dieser Eheauflösung oder gleichem Antragsfall getroffen"
        result
    | _,_ => gap retainedSource "Hypothetischer Wille ist dem Ereignis oder dem konkreten Verfahren des gesetzlichen Eheauflösungsgrunds zugeordnet"]

def ContentReview.completeInventory (p : ContentReview) : Guard :=
  let omitted := p.intention.filter fun e =>
    p.intentionMatchesCase e && e.wouldMakeThisDispositionDespiteThisBreakdown == .yes &&
      !p.dispositions.any (fun d => d.author == e.author && d.disposition == e.disposition &&
        d.testament == e.testament && d.belongsToThisJointWill == .yes)
  if p.entireDispositionInventoryExamined == .yes && !omitted.isEmpty then
    .all (omitted.map fun e => fact entireSource
      s!"Die Akte enthält die positiv zur Aufrechterhaltung geprüfte Verfügung {e.disposition} von {e.author} außerhalb der als vollständig bezeichneten Inventur"
      .disputed)
  else fact entireSource "Das gesamte Testament ist nach seinen einzelnen in Betracht kommenden Verfügungen erfasst"
    (if p.entireDispositionInventoryExamined == .no then .unknown else p.entireDispositionInventoryExamined)

def ContentReview.ineffectiveInEntirety (p : ContentReview) : Guard :=
  let closure := p.completeInventory
  .all [p.case.generalEffect,closure,
    if closure.gaps.any (·.evidence == .disputed) then .top else .all [
      .check "Die im Einzelfall ausgewertete Liste enthält bezeichnete, unterschiedliche Verfügungen"
        (!p.dispositions.isEmpty &&
          (p.dispositions.map (fun d => (d.author,d.disposition))).eraseDups.length == p.dispositions.length),
      .all (p.dispositions.map fun d => .all [d.bound p.case,.deny (p.wouldKeep d)])]]

def ContentReview.retained (p : ContentReview) (d : DispositionRef) : Guard := .all [
  p.case.generalEffect,p.wouldKeep d]

def ContentReview.ineffectivePart (p : ContentReview) (d : DispositionRef) : Guard := .all [
  p.case.generalEffect,d.bound p.case,.deny (p.wouldKeep d)]

def ContentReview.findings (p : ContentReview) : List (Branch String) :=
  let r := p.case
  let subject := r.instrument.subject
  let t := r.opening.deathAt
  [emit "2268-marital-breakdown-engages-the-whole-instrument-rule" subject
      "Der festgestellte ehebezogene Tatbestand erfasst den gesamten Inhalt des gemeinschaftlichen Testaments. Jede gesetzliche Erhaltung wird eigens geprüft."
      entireSource r.generalEffect t,
   emit "2268-entire-joint-will-ineffective-under-the-closed-content-review" subject
      "Im erfassten Gesamtinhalt bleibt keine nach § 2268 Absatz 2 aufrechtzuerhaltende Verfügung."
      entireSource p.ineffectiveInEntirety t] ++
  p.dispositions.flatMap fun d => [
    emit "2268-identified-disposition-retained-despite-marital-breakdown" (subject ++ " · " ++ d.author ++ " · " ++ d.disposition)
      "Die einzeln bezeichnete Verfügung bleibt trotz des Eheauflösungsgrunds wegen des konkret festgestellten hypothetischen Willens wirksam."
      retainedSource (p.retained d) t,
    emit "2268-identified-disposition-ineffective-for-marital-breakdown" (subject ++ " · " ++ d.author ++ " · " ++ d.disposition)
      "Für die einzeln bezeichnete Verfügung greift die Rechtsfolge des § 2268 Absatz 1. Die gesetzliche Ausnahme ist im konkreten Fall ausgeschlossen."
      entireSource (p.ineffectivePart d) t]

namespace Examples

open TestamentaryDesignations.Execution (Facts)

private def first : Will := ⟨⟨"Gemeinschaftliche Testamentsakte T77","Inhalt nach Auflösung dieser Ehe",940,.yes⟩,
  "Gemeinschaftliches Testament T77","Odilia Brecht",Observed.at 320⟩
private def second : Will := {first with testator := "Katja Brecht",executed := Observed.at 330}
private def personal (w : Will) : Facts := ⟨w,.yes,.personal w.testator .yes⟩
private def spouses : JointInstrument := ⟨personal first,personal second,"Ehe R70",.spouses .yes,.yes⟩
private def opening : Gift := ⟨first,"Vermächtnis an Bürgerbücherei","Erbschaft Odilia",720,.yes,.yes,.unknown,.unknown⟩
private def ended : Relationship.Dissolution := ⟨spouses.relation,first.testator,second.testator,Observed.at 510,.yes⟩
private def current : Review := ⟨.separatelyChecked spouses .yes,.first,opening,.dissolved ended,.yes⟩
private def library : DispositionRef := ⟨first.id,opening.clause,first.testator,.yes⟩
private def garden : DispositionRef := ⟨first.id,"Anordnung zum Gemeinschaftsgarten",second.testator,.yes⟩
private def report (d : DispositionRef) (wanted : Evidence) (cause : Relationship.Cause := .dissolvedMarriage) :
    IntentionEvidence :=
  let situation := if cause == .dissolvedMarriage then BreakdownReference.dissolutionAt 510 else
    BreakdownReference.pendingCase "Gerichtliche Scheidung S9"
  ⟨spouses.relation,first.id,d.author,d.disposition,cause,situation,wanted⟩
private def broad : ContentReview := ⟨current,[library,garden],.yes,[report library .no,report garden .no]⟩
private def keepsLibrary : ContentReview := {broad with intention := [report library .yes,report garden .no]}
private def declaredCompleteButOmitted : ContentReview := {keepsLibrary with dispositions := [garden]}
private def boundWithoutPrivilegedClause : ContentReview := {keepsLibrary with case.opening.clauseIdentified := .no}
private def reversedDissolution : Relationship.Dissolution :=
  {ended with testator := second.testator,partner := first.testator}
private def petition : Relationship.Track := ⟨spouses.relation,first.testator,second.testator,"Gerichtliche Scheidung S9",
  some opening.deathAt,.yes,some ⟨spouses.relation,"Gerichtliche Scheidung S9",first.testator,.divorceApplication,Observed.at 630,.yes⟩,none,.yes⟩
private def divorce : Review := {current with breakdown := .divorce petition}
private def annulmentFiling : Relationship.Track :=
  ⟨spouses.relation,first.testator,second.testator,petition.proceeding,some opening.deathAt,.yes,
    some ⟨spouses.relation,petition.proceeding,first.testator,.annulmentApplication,Observed.at 640,.yes⟩,none,.yes⟩
private def annulment : Review := {current with breakdown := .annulment annulmentFiling}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 19000
set_option maxHeartbeats 45000000

theorem dissolution_and_pending_divorce_or_annulment_have_separate_requirements :
    current.generalEffect.established &&
    ({current with breakdown := .dissolved reversedDissolution}.generalEffect).established &&
    boundWithoutPrivilegedClause.case.generalEffect.established &&
    (boundWithoutPrivilegedClause.retained library).established &&
    divorce.generalEffect.established &&
    annulment.generalEffect.established &&
    ({current with breakdown := .dissolved {ended with effective := Observed.at 810}}.generalEffect).established false &&
    ({current with breakdown := .divorce {petition with ownApplication := none}}.generalEffect).established false &&
    ({current with breakdown := .annulment {annulmentFiling with ownApplication := none}}.generalEffect).established false &&
    openGuard ({current with breakdown := .unknown}.generalEffect) := by decide

theorem a_clauses_proved_continuation_can_defeat_ineffectiveness_in_entirety_without_preserving_other_parts :
    broad.ineffectiveInEntirety.established &&
    keepsLibrary.case.generalEffect.established &&
    (keepsLibrary.retained library).established &&
    (keepsLibrary.ineffectivePart garden).established &&
    (keepsLibrary.retained garden).established false &&
    keepsLibrary.ineffectiveInEntirety.established false := by decide

theorem completeness_and_the_correct_counterfactual_are_needed_for_the_concrete_legal_effects :
    openGuard ({broad with entireDispositionInventoryExamined := .unknown}.ineffectiveInEntirety) &&
    openGuard declaredCompleteButOmitted.ineffectiveInEntirety &&
    declaredCompleteButOmitted.ineffectiveInEntirety.gaps.any (·.evidence == .disputed) &&
    (declaredCompleteButOmitted.retained library).established &&
    openGuard ({keepsLibrary with intention := [report library .yes .pendingDivorce,report garden .no]}.retained library) &&
    openGuard ({keepsLibrary with intention := [{report library .yes with situation := .dissolutionAt 440},
      report garden .no]}.retained library) &&
    openGuard ({keepsLibrary with intention := [report library .yes,report library .no,report garden .no]}.retained library) &&
    ({keepsLibrary with case := {current with breakdown := .noneAfterReview}}.retained library).established false := by decide

private def row (id label : String) (f : ContentReview) : PackageCase :=
  ⟨"JTD-" ++ id,label,f.findings,some spouses.asOf,[],
    ["Behandelt sind die beteiligten Personen und Verfügungen beim konkret ausgewiesenen ersten Erbfall."]⟩

def cases : List PackageCase := [
  row "DISSOLVED-ALL" "Die Ehe war bei der Errichtung wirksam und wurde vor dem ersten Tod aufgelöst. Für alle beiden geprüften Verfügungen ist der gegenteilige hypothetische Wille festgestellt."
    broad,
  row "THIRD-PARTY-RETAINED" "Das Vermächtnis an die Bürgerbücherei wäre auch nach dieser Auflösung verfügt worden. Die andere Anordnung wäre es nicht."
    keepsLibrary,
  row "OTHER-CLAUSE-NOT-REQUIRED" "Die einzelne zur Kennzeichnung des Erbfalls gewählte Klausel ist nicht verifiziert. Der erste Todesfall und die anders bezeichnete zu erhaltende Verfügung sind selbständig belegt."
    boundWithoutPrivilegedClause,
  row "CONTRADICTED-INVENTORY" "Die Akte beansprucht Vollständigkeit, lässt aber eine anderweitig positiv geprüfte Verfügung aus. Der Gesamtbefund bleibt streitig."
    declaredCompleteButOmitted,
  row "EITHER-PARTY-IN-DISSOLUTION-RECORD" "Die rechtswirksame Auflösung betrifft dieselbe Ehe. Die mitwirkenden Personen stehen im Auflösungsbeleg in umgekehrter Reihenfolge."
    {broad with case.breakdown := .dissolved reversedDissolution},
  row "INTENTION-OPEN" "Die Eheauflösung ist belegt. Ob die vermächtnisgebende Ehegattin ihre Anordnung danach stehen lassen wollte, ist offen."
    {keepsLibrary with intention := [report garden .no]},
  row "OTHER-BREAKDOWN-INTENTION" "Der positive hypothetische Wille bezieht sich auf einen Scheidungsantrag. Für die tatsächliche Auflösung liegt dieser konkrete Befund nicht vor."
    {keepsLibrary with intention := [report library .yes .pendingDivorce,report garden .no]},
  row "DIVORCE-PROCEEDING" "Beim Tod lagen die beurteilten Voraussetzungen für die Scheidung und der eigene Antrag vor."
    {broad with case := divorce,intention := [report library .no .pendingDivorce,report garden .no .pendingDivorce]},
  row "ANNULMENT-PROCEEDING" "Beim Tod lagen Antragsberechtigung und der vom Erblasser tatsächlich gestellte Antrag auf Eheaufhebung vor."
    {broad with case := annulment,intention := [report library .no .pendingAnnulment,report garden .no .pendingAnnulment]},
  row "NO-APPLICATION" "Beim Tod sind Voraussetzungen zur Scheidung festgestellt. Eigener Antrag oder rechtlich einschlägige Zustimmung sind ausdrücklich ausgeschlossen."
    {broad with case := {divorce with breakdown := .divorce {petition with ownApplication := none}}},
  row "LATE-DISSOLUTION" "Die erklärte Auflösung der Ehe liegt nach dem Tod, für den die konkrete Wirkung beurteilt wird."
    {broad with case := {current with breakdown := .dissolved {ended with effective := Observed.at 810}}}]

end Examples

def package : Package := ⟨"joint-testament-dissolution",
  "Wirkung von Eheauflösung und Verfahrenslage auf das gemeinschaftliche Testament nach § 2268 BGB",Examples.cases⟩

end GermanLegalLean.BGB.JointTestamentDissolution
