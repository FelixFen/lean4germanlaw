import GermanLegalLean.Statutes.BGB.OrdinaryTestamentForms
import GermanLegalLean.Statutes.BGB.MarriageContracts
import GermanLegalLean.Statutes.BGB.PerformanceBreach

namespace GermanLegalLean.BGB.InheritanceContractFormation

open InheritanceAcceptance (Observed)
open OrdinaryTestamentForms (Presentation)
open PerformanceBreach (Occurrence)

abbrev personalSource := "bgb.2274.1.testator-must-conclude-inheritance-contract-personally"
abbrev capacitySource := "bgb.2275.1.only-an-unrestricted-competent-person-can-contract-as-testator"
abbrev regularSource := "bgb.2276.1.1.inheritance-contract-in-notarial-record-with-simultaneous-presence"
abbrev applicationSource := "bgb.2276.1.2.corresponding-testament-form-provisions-cover-both-contracting-parties"
abbrev marriedSource := "bgb.2276.2.1.marriage-contract-form-suffices-for-the-shared-instrument"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def emit (id subject outcome source : String) (g : Guard) (time : Option Tick := none) : Branch String :=
  ⟨id,[source],subject,outcome,g,if g.established then time else none⟩

inductive ContractRole where
  | testator | counterpartyOnly | unknown | disputed
  deriving Repr, BEq

inductive Participation where
  | personally (who : String) (thisIsThisPersonsOwnAppearance : Evidence)
  | represented (who : String) (legallyAuthorizedForThisContract : Evidence)
  | unknown | disputed
  deriving Repr

def Participation.appearing : Participation → String
  | .personally who _ | .represented who _ => who
  | _ => ""

def Participation.forSide (p : Participation) (side source : String) (permitRepresentation : Bool) : Guard :=
  match p with
  | .personally who proved => .all [
      .check "Anwesender und Vertragspartei sind dieselbe Person" (who == side),
      fact source "Die Person erscheint und erklärt selbst auf dieser Seite" proved]
  | .represented who authorized => .all [
      .check "Der benannte Vertreter ist eine andere konkrete Person" (!who.isEmpty && who != side),
      .check "Vertretung ist bei dieser Rolle im Erbvertrag eröffnet" permitRepresentation,
      fact source "Genau diese Vertretung ist für den konkreten Vertrag rechtlich erlaubt und umfasst die Erklärung" authorized]
  | .unknown => gap source "Ob auf dieser Vertragsseite die Partei persönlich oder ein Vertreter handelt"
  | .disputed => fact source "Persönliche Errichtung oder Handeln als Vertreter ist für diese Vertragsseite streitig" .disputed

structure CapacityAt where
  person : String
  atConclusion : Tick
  findings : PersonFacts
  legalAgeAndConditionsAreAssessedAtThisTime : Evidence := .unknown
  deriving Repr

def CapacityAt.bound (c : CapacityAt) (person : String) (time : Tick) (source : String) : Guard := .all [
  .check "Geschäftsfähigkeitsbefund ist genau dieser rechtsgeschäftlich handelnden Person und Zeit zugeordnet"
    (c.person == person && c.atConclusion == time),
  fact source "Vollendetes Lebensalter und Zustände sind für den konkret bezeichneten Zeitpunkt rechtlich eingeordnet"
    c.legalAgeAndConditionsAreAssessedAtThisTime]

def CapacityAt.full (c : CapacityAt) (person : String) (time : Tick) : Guard :=
  .all [c.bound person time capacitySource,c.findings.adult time,.deny (c.findings.incapable time)]

structure Party where
  person : String
  role : ContractRole
  contribution : Participation
  actualContractRoleEstablished : Evidence := .unknown
  actorCapacity : CapacityAt
  declarationLegallySufficientApartFromExaminedForm : Evidence := .unknown
  separatelyCheckedPrincipalCapacity : Option CapacityAt := none
  deriving Repr

def Party.testatorRole (p : Party) (source : String) : Guard := .all [
  .check "Die Vertragspartei ist bezeichnet" !p.person.isEmpty,
  fact source "Die rechtliche Rolle ist für diesen konkreten Erbvertrag zugeordnet" p.actualContractRoleEstablished,
  match p.role with
  | .testator => .top
  | .counterpartyOnly => .bottom
  | .unknown => gap source "Ob die bezeichnete Vertragspartei als Erblasser handelt"
  | .disputed => fact source "Rolle der bezeichneten Vertragspartei ist streitig" .disputed]

def Party.personalTestator (p : Party) : Guard :=
  .all [p.testatorRole personalSource,p.contribution.forSide p.person personalSource false]

def Party.eligibleTestator (p : Party) (when : Tick) : Guard :=
  let actual := if p.contribution.appearing == p.person then some p.actorCapacity else p.separatelyCheckedPrincipalCapacity
  .all [p.testatorRole capacitySource,match actual with
    | some c => c.full p.person when
    | none => gap capacitySource "Geschäftsfähigkeit der als Erblasser rechtlich betroffenen Person ist unabhängig von der Person des Erklärenden geprüft"]

def Party.substantive (p : Party) (when : Tick) (source : String) : Guard :=
  let normal := Guard.all [
    fact source "Die rechtliche Vertragsrolle ist für diese Person bestimmt" p.actualContractRoleEstablished,
    p.actorCapacity.bound p.contribution.appearing when source,
    .deny (p.actorCapacity.findings.nullDeclaration when),
    fact source "Die handelnde Person gibt im Übrigen eine rechtlich ausreichende Vertragserklärung auf dieser Seite ab"
      p.declarationLegallySufficientApartFromExaminedForm]
  let role := match p.role with
    | .testator => .all [p.personalTestator,p.eligibleTestator when]
    | .counterpartyOnly => p.contribution.forSide p.person source true
    | .unknown => gap source "Die Voraussetzungen der konkreten Vertragsrolle für diese Erklärung sind eingeordnet"
    | .disputed => fact source "Vertragsrolle der erklärenden Person ist streitig" .disputed
  .all [normal,role]

structure Contract where
  id : String
  caseId : String
  first : Party
  second : Party
  concluded : Occurrence
  asOf : Tick
  appliesInThisEdition : Evidence := .unknown
  bothDeclareAboutThisContract : Evidence := .unknown
  deriving Repr

def Contract.bound (c : Contract) (source : String) : Guard := .all [
  .check "Erbvertrag, Fallakte und zwei Vertragsparteien sind eindeutig zugeordnet"
    (!c.id.isEmpty && !c.caseId.isEmpty && !c.first.person.isEmpty && !c.second.person.isEmpty &&
      c.first.person != c.second.person && !c.concluded.name.isEmpty),
  c.concluded.observed c.asOf "Bezeichnete Abgabe der für diesen Abschluss untersuchten Erklärungen" [source],
  fact source "Die gepinnte Fassung gilt für den konkreten Vertrag" c.appliesInThisEdition,
  fact source "Beide untersuchten Vertragserklärungen betreffen den bezeichneten Erbvertrag"
    c.bothDeclareAboutThisContract,
  .any [c.first.testatorRole source,c.second.testatorRole source]]

inductive NotarialDeclaration where
  | direct (personallyDeclaredMeaningInRecognizedWay : Evidence)
  | handedWriting (writing : String) (handedAt : Occurrence) (presentation : Presentation)
      (lastWillOrContractualDeclarationIsPreciselyIdentified : Evidence) (handoverRecorded : Evidence)
  | handedWritingWithCapacity (writing : String) (handedAt : Occurrence) (presentation : Presentation)
      (lastWillOrContractualDeclarationIsPreciselyIdentified : Evidence) (handoverRecorded : Evidence)
      (capacityAtHandover : CapacityAt)
  | unknown | disputed
  deriving Repr

structure NotarialAppearance where
  side : String
  actor : String
  session : String
  present : Occurrence
  testatorStatesUnableToRead : Evidence := .unknown
  notaryConvincedUnableToRead : Evidence := .unknown
  declaration : NotarialDeclaration
  deriving Repr

def NotarialAppearance.bound (a : NotarialAppearance) (p : Party) (c : Contract) (session : String) : Guard := .all [
  .check "Die in derselben Sitzung anwesende Person und die zugeordnete Vertragsseite sind bezeichnet"
    (a.side == p.person && a.actor == p.contribution.appearing && a.session == session &&
      !session.isEmpty && !a.actor.isEmpty && !a.present.name.isEmpty),
  a.present.observed c.asOf "Konkret anwesende Vertragsperson in der notariellen Verhandlung" [regularSource],
  .check "Anwesenheit gehört genau zum gemeinsamen Abschluss" (a.present.atTime == c.concluded.atTime)]

def NotarialAppearance.writingHandover (a : NotarialAppearance) (c : Contract) (paper : String)
    (actual : Occurrence) (state : Presentation) (declared recorded : Evidence) (capacity : Option CapacityAt) : Guard :=
  let source := applicationSource
  .all [
    .check "Übergebene Schrift und eigenständiger Übergabevorgang sind bezeichnet" (!paper.isEmpty && !actual.name.isEmpty),
    actual.observed c.asOf "Tatsächliche Schriftübergabe in der notariellen Sitzung" [source],
    .check "Die persönlich übergebene Schrift lag beim gemeinsamen Vertragsabschluss bereits vor"
      (actual.atTime ≤ c.concluded.atTime),
    fact source "Bei der Übergabe in dieser notariellen Verhandlung wurde die Schrift als Träger der konkreten Erklärung bezeichnet" declared,
    fact source "Genau diese persönliche Übergabe ist derselben gemeinsamen Verhandlung und deren Niederschrift konkret zugeordnet" recorded,
    .deny (.any [fact source "Die Person hat angegeben, Geschriebenes nicht lesen zu können" a.testatorStatesUnableToRead,
      fact source "Der Notar ist von der Lesebeschränkung überzeugt" a.notaryConvincedUnableToRead]),
    .any [state.openAtDelivery,match capacity with
      | some checked => .all [checked.bound a.actor actual.atTime source,checked.findings.adult actual.atTime]
      | none => gap source "Für eine verschlossene Schrift ist die Volljährigkeit bei der konkreten Übergabe gesondert festgestellt"]]

def NotarialAppearance.permittedDeclaration (a : NotarialAppearance) (p : Party) (c : Contract) : Guard :=
  match a.declaration with
  | .direct proof => fact applicationSource "Die anwesende Person hat ihre Erklärung gegenüber dem Notar in der rechtlich vorgesehenen Weise abgegeben" proof
  | .handedWriting paper actual state declared recorded =>
    a.writingHandover c paper actual state declared recorded
      (if actual.atTime == c.concluded.atTime then some p.actorCapacity else none)
  | .handedWritingWithCapacity paper actual state declared recorded capacity =>
    a.writingHandover c paper actual state declared recorded (some capacity)
  | .unknown => gap applicationSource "Der rechtlich zulässige Weg der Erklärung dieser anwesenden Person ist bestimmt"
  | .disputed => fact applicationSource "Tatsächlicher notarieller Erklärungsweg dieser Vertragsseite ist streitig" .disputed

def NotarialAppearance.noDeclarationDefectAtHandover (a : NotarialAppearance) : Guard :=
  match a.declaration with
  | .handedWritingWithCapacity _ actual _ _ _ capacity => .all [
      capacity.bound a.actor actual.atTime capacitySource,
      .deny (capacity.findings.nullDeclaration actual.atTime)]
  | _ => .top

structure NotarialRecord where
  contract : String
  session : String
  notary : String
  document : String
  first : NotarialAppearance
  second : NotarialAppearance
  properlyRecordedInUnifiedRecord : Evidence := .unknown
  deriving Repr

def NotarialRecord.together (r : NotarialRecord) (c : Contract) : Guard := .all [
  c.bound regularSource,
  .check "Bezeichnete Niederschrift dieses Erbvertrags ist der notariellen Verhandlung zugeordnet"
    (r.contract == c.id && !r.notary.isEmpty && !r.document.isEmpty &&
      r.first.actor != r.notary && r.second.actor != r.notary),
  if r.first.actor == r.second.actor then
    gap regularSource "Zulässigkeit der Mitwirkung derselben anwesenden Person auf beiden Vertragsseiten"
  else .top,
  r.first.bound c.first c r.session,r.second.bound c.second c r.session,
  fact regularSource "Beide Erklärungen sind ordnungsgemäß in dieser gemeinsamen notariellen Niederschrift protokolliert"
    r.properlyRecordedInUnifiedRecord]

def NotarialRecord.correspondingForm (r : NotarialRecord) (c : Contract) : Guard := .all [
  r.together c,r.first.permittedDeclaration c.first c,r.second.permittedDeclaration c.second c]

inductive MarriedOrEngaged where
  | spouses (statusAtConclusion : Evidence)
  | engaged (statusAtConclusion : Evidence)
  | other | unknown | disputed
  deriving Repr

structure CombinedRecord where
  inheritanceContract : String
  jointDocument : String
  marriageContract : MarriageContracts.Contract
  marriageForm : MarriageContracts.FormRoute
  relationship : MarriedOrEngaged
  madeIntoOneDocument : Evidence := .unknown
  appliesToThisInheritancePartIfSpecialSubstitute : Evidence := .unknown
  deriving Repr

def CombinedRecord.satisfies (r : CombinedRecord) (c : Contract) : Guard :=
  let source := marriedSource
  let marriage := r.marriageContract
  .all [c.bound source,
    .check "Ehevertrag und Erbvertrag betreffen dieselben beiden Parteien und denselben Abschluss"
      (r.inheritanceContract == c.id && !r.jointDocument.isEmpty && marriage.id != c.id && marriage.asOf == c.asOf &&
        marriage.signed.time == some c.concluded.atTime &&
        ((marriage.marriage.first == c.first.person && marriage.marriage.second == c.second.person) ||
         (marriage.marriage.first == c.second.person && marriage.marriage.second == c.first.person))),
    (match r.relationship,marriage.timing with
     | .spouses e,.existing _ => fact source "Es handelt sich im Abschlusszeitpunkt um dieselben miteinander verheirateten Beteiligten" e
     | .engaged e,.intended _ _ => fact source "Der nachweisliche Eheplan ist im Abschlusszeitpunkt ein Verlöbnis der Beteiligten" e
     | .disputed,_ | _,.disputed => fact source "Ehe oder Verlöbnis der Parteien bei gemeinsamem Abschluss ist streitig" .disputed
     | .unknown,_ | _,.unknown => gap source "Ehe oder Verlöbnis gerade dieser beiden Vertragsparteien beim gemeinsamen Abschluss"
     | _,_ => .bottom),
    r.marriageForm.satisfied marriage,
    fact source "Beide Vertragsinhalte sind in dieser konkreten gemeinsamen Urkunde verbunden" r.madeIntoOneDocument,
    match r.marriageForm with
    | .jointNotarial notarial =>
      let actorFor (person : String) :=
        if notarial.first.forSpouse == person then notarial.first.actor else notarial.second.actor
      .all [.check "Die geprüfte Ehevertragsurkunde ist die gemeinsame Urkunde" (notarial.record == r.jointDocument),
        .check "Die konkrete für den Ehevertrag beurkundete Beteiligung ist den Erklärenden desselben Erbvertrags zugeordnet"
          (actorFor c.first.person == c.first.contribution.appearing &&
            actorFor c.second.person == c.second.contribution.appearing)]
    | .judicialSubstitute _ protocol _ _ => .all [
      .check "Geprüfter Protokollersatz betrifft die gemeinsame Urkunde" (protocol == r.jointDocument),
      fact source "Eine etwaige Ersatzform des Ehevertrags erfasst rechtlich auch den verbundenen erbrechtlichen Vertragsteil"
        r.appliesToThisInheritancePartIfSpecialSubstitute]
    | _ => .top]

structure Review where
  contract : Contract
  ordinary : Option NotarialRecord := none
  combined : Option CombinedRecord := none
  otherFormRoutesExcluded : Evidence := .unknown
  deriving Repr

private def Review.formUsing (r : Review) (ordinary : NotarialRecord → Guard) : Guard := .any [
  r.ordinary.elim .bottom ordinary,
  r.combined.elim .bottom (·.satisfies r.contract),
  if r.otherFormRoutesExcluded == .yes then .bottom else
    fact regularSource "Weitere konkret in Betracht kommende gesetzliche Formwege sind aufgeklärt"
      (if r.otherFormRoutesExcluded == .disputed then .disputed else .unknown)]

def Review.form (r : Review) : Guard := r.formUsing (·.correspondingForm r.contract)

def Review.satisfiesAllCheckedRules (r : Review) : Guard :=
  .all [r.contract.bound regularSource,r.formUsing (fun record => .all [record.correspondingForm r.contract,
      record.first.noDeclarationDefectAtHandover,record.second.noDeclarationDefectAtHandover]),
    r.contract.first.substantive r.contract.concluded.atTime regularSource,
    r.contract.second.substantive r.contract.concluded.atTime regularSource]

def Review.findings (r : Review) : List (Branch String) :=
  let c := r.contract
  let t := some c.concluded.atTime
  let reviewed source := if r.otherFormRoutesExcluded == .yes then Guard.bottom else
    gap source "Geprüfter Formweg für diesen Erbvertrag ist festgestellt"
  [emit "2276-inheritance-contract-in-the-notarial-record-at-joint-presence" c.id
      "Die beiden genau zugeordneten Vertragsseiten sind zum Abschluss in der notariellen Sitzung anwesend und ihre Erklärungen werden gemeinsam protokolliert."
      regularSource (r.ordinary.elim (reviewed regularSource) (·.together c)) t,
   emit "2276-declaration-requirements-apply-on-both-concrete-contracting-sides" c.id
      "Die beiderseits anzuwendenden Anforderungen an die konkret gewählten Erklärungswege nach §§ 2231 bis 2233 sind erfüllt."
      applicationSource (r.ordinary.elim (reviewed applicationSource) (·.correspondingForm c)) t,
   emit "2276-marriage-contract-form-supplies-inheritance-contract-form-in-the-shared-instrument" c.id
      "Die geprüfte gesetzliche Form des Ehevertrags deckt auch den Erbvertrag zwischen den miteinander verheirateten oder verlobten Personen in derselben Urkunde."
      marriedSource (r.combined.elim (reviewed marriedSource) (·.satisfies c)) t,
   emit "2276-formation-meets-the-examined-person-capacity-and-form-requirements" c.id
      "Für den bezeichneten Erbvertrag sind der einschlägige Formweg sowie die geprüften Anforderungen an die beteiligten Personen erfüllt."
      regularSource r.satisfiesAllCheckedRules t] ++
  [c.first,c.second].flatMap fun p =>
    let subject := c.id ++ " · " ++ p.person
    [emit "2274-testator-participated-personally" subject
        "Die bezeichnete als Erblasser handelnde Person erklärt selbst."
        personalSource (.all [c.bound personalSource,p.personalTestator]) t,
     emit "2275-the-testator-is-unrestricted-in-contractual-capacity" subject
        "Im geprüften Abschlusszeitpunkt ist diese als Erblasser handelnde Person unbeschränkt geschäftsfähig."
        capacitySource (.all [c.bound capacitySource,p.eligibleTestator c.concluded.atTime]) t]

namespace Examples

private def elapsed : Tick := 640
private def maturity (person : String) (age : Nat := 37) : CapacityAt :=
  ⟨person,elapsed,⟨some age,.no,.no,.no,.no,.no⟩,.yes⟩
private def testator : Party :=
  ⟨"Neda Palm",.testator,.personally "Neda Palm" .yes,.yes,maturity "Neda Palm",.yes,none⟩
private def secondary : Party :=
  ⟨"Tilda Palm",.counterpartyOnly,.personally "Tilda Palm" .yes,.yes,maturity "Tilda Palm",.yes,none⟩
private def contract : Contract := ⟨"Erbvertrag E379","Urkundenakte A25",testator,secondary,
  ⟨"Gemeinsame Erklärung R4",elapsed,.yes⟩,900,.yes,.yes⟩
private def session := "Verhandlung H11"
private def appearance (p : Party) (id : String) : NotarialAppearance :=
  ⟨p.person,p.contribution.appearing,session,⟨id,elapsed,.yes⟩,.no,.no,.direct .yes⟩
private def minutes : NotarialRecord := ⟨contract.id,session,"Notarin Wall","Urschrift U7",appearance testator "Mitwirkung 1",
  appearance secondary "Mitwirkung 2",.yes⟩
private def ordinary : Review := ⟨contract,some minutes,none,.yes⟩
private def substitute (p : Party) (proxy : String) : Party := {
  p with
  contribution := .represented proxy .yes
  actorCapacity := maturity proxy
  separatelyCheckedPrincipalCapacity := some p.actorCapacity }
private def representativeSecond := substitute secondary "Inga Lu"
private def representedCounterparty : Review := ⟨{contract with second := representativeSecond},
  some {minutes with second := appearance representativeSecond "Bevollmächtigte Vertragsseite"},none,.yes⟩
private def representedTestator : Review :=
  let actual := substitute testator "Greta Lo"
  ⟨{contract with first := actual},some {minutes with first := appearance actual "Vertreterin"},none,.yes⟩
private def minorTestator : Review := {ordinary with contract.first.actorCapacity := maturity testator.person 17}
private def notCapable : PersonFacts := ⟨some 40,.yes,.yes,.no,.no,.no⟩
private def incapableAdult : Review := {ordinary with contract.first.actorCapacity.findings := notCapable}
private def transientDeclaration : Review := {ordinary with contract.first.actorCapacity.findings.unconscious := .yes}
private def writtenForm (s : Presentation) : NotarialDeclaration :=
  .handedWriting "Abschrift Z9" ⟨"Verhandlungsübergabe Z10",elapsed,.yes⟩ s .yes .yes
private def earlierWriting (presentation : Presentation) (recorded : Evidence) : NotarialDeclaration :=
  .handedWriting "Abschrift Z9" ⟨"Persönliche Übergabe vor Abschluss Z11",elapsed - 8,.yes⟩ presentation .yes recorded
private def withSecondDeclaration (declaration : NotarialDeclaration) : Review :=
  {ordinary with ordinary := some {minutes with second.declaration := declaration}}
private def earlyOpen : Review := withSecondDeclaration (earlierWriting .openWriting .yes)
private def earlySealed : Review := withSecondDeclaration (earlierWriting .closedWriting .yes)
private def earlySealedAdult : Review := withSecondDeclaration (.handedWritingWithCapacity "Abschrift Z9"
  ⟨"Persönliche Übergabe vor Abschluss Z11",elapsed - 8,.yes⟩ .closedWriting .yes .yes
  {secondary.actorCapacity with atConclusion := elapsed - 8})
private def earlyUnconscious : Review := withSecondDeclaration (.handedWritingWithCapacity "Abschrift Z9"
  ⟨"Persönliche Übergabe vor Abschluss Z11",elapsed - 8,.yes⟩ .openWriting .yes .yes
  {secondary.actorCapacity with
    atConclusion := elapsed - 8
    findings.unconscious := .yes})
private def lateWriting : Review := withSecondDeclaration (.handedWriting "Abschrift Z9"
  ⟨"Übergabe nach dem Abschluss",elapsed + 8,.yes⟩ .openWriting .yes .yes)
private def sealedForMinor : Review :=
  let minor := {secondary with actorCapacity := maturity secondary.person 17}
  let signed := {minutes with second.declaration := writtenForm .closedWriting}
  ⟨{contract with second := minor},some signed,none,.yes⟩
private def openForMinor : Review := {sealedForMinor with ordinary := some {minutes with second.declaration := writtenForm .openWriting}}
private def nonReader : Review :=
  let signed := {minutes with second.declaration := writtenForm .openWriting}
  {ordinary with ordinary := some {signed with second.notaryConvincedUnableToRead := .yes}}

open MarriageImpediments (Key)

private def spouses : Key := ⟨"Ehe B17",testator.person,secondary.person⟩
private def couple : FamilySupport.Couple := ⟨spouses,elapsed,contract.asOf,.yes,.yes,.no⟩
private def marital : MarriageContracts.Contract :=
  ⟨spouses,"Ehevertrag M6",.known elapsed,contract.asOf,.existing couple,.yes,.yes⟩
private def marriageMinutes : MarriageContracts.JointRecording := ⟨marital.id,session,minutes.notary,minutes.document,
  ⟨testator.person,testator.person,session,.known elapsed,.yes⟩,
  ⟨secondary.person,secondary.person,session,.known elapsed,.yes⟩,.yes⟩
private def together : CombinedRecord := ⟨contract.id,minutes.document,marital,.jointNotarial marriageMinutes,.spouses .yes,.yes,.unknown⟩
private def combined : Review := ⟨contract,none,some together,.yes⟩
private def fianceForm : CombinedRecord := {
  together with
  marriageContract.timing := .intended (.known 710) .yes
  relationship := .engaged .yes }
private def differentRecord : Review := {combined with combined := some {together with jointDocument := "Andere Urschrift"}}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 22000
set_option maxHeartbeats 46000000

theorem only_the_testator_must_act_personally_and_his_capacity_is_an_independent_finding :
    ordinary.satisfiesAllCheckedRules.established &&
    representedCounterparty.satisfiesAllCheckedRules.established &&
    representedTestator.satisfiesAllCheckedRules.established false &&
    representedTestator.contract.first.personalTestator.established false &&
    (representedTestator.contract.first.eligibleTestator elapsed).established := by decide

theorem testamentary_age_and_attributed_capacity_and_declaration_validity_are_separate :
    (ordinary.contract.first.eligibleTestator elapsed).established &&
    (minorTestator.contract.first.eligibleTestator elapsed).established false &&
    (incapableAdult.contract.first.eligibleTestator elapsed).established false &&
    (transientDeclaration.contract.first.eligibleTestator elapsed).established &&
    transientDeclaration.satisfiesAllCheckedRules.established false &&
    openGuard ({testator with actorCapacity.findings.completedAge := none}.eligibleTestator elapsed) := by decide

theorem both_notarial_appearances_and_their_concrete_declaration_methods_are_needed :
    (minutes.together contract).established &&
    ({minutes with second.present.atTime := 660}.together contract).established false &&
    sealedForMinor.form.established false && openForMinor.form.established &&
    nonReader.form.established false := by decide

theorem a_document_handed_over_during_the_same_notarial_session_can_precede_the_contract :
    earlyOpen.satisfiesAllCheckedRules.established && lateWriting.form.established false &&
    (withSecondDeclaration (earlierWriting .openWriting .no)).form.established false &&
    openGuard earlySealed.form && earlySealedAdult.satisfiesAllCheckedRules.established &&
    earlyUnconscious.form.established && earlyUnconscious.satisfiesAllCheckedRules.established false := by decide

theorem the_combined_marital_deed_is_a_distinct_form_route_for_the_same_document :
    combined.form.established && combined.satisfiesAllCheckedRules.established &&
    (fianceForm.satisfies contract).established &&
    differentRecord.form.established false &&
    ({together with relationship := .other}.satisfies contract).established false &&
    ({combined with contract.first.actorCapacity := minorTestator.contract.first.actorCapacity}.satisfiesAllCheckedRules).established false := by decide

private def row (id description : String) (r : Review) : PackageCase :=
  ⟨"ICF-" ++ id,description,r.findings,some contract.asOf,[],
    ["Geprüft sind persönliche Beteiligung, Geschäftsfähigkeit und der erfasste Formweg des konkreten Erbvertrags."]⟩

def cases : List PackageCase := [
  row "PERSONAL-AND-SIMULTANEOUS" "Beide Vertragsseiten sind bei der notariellen Niederschrift gleichzeitig beteiligt. Die als Erblasserin auftretende Volljährige erklärt persönlich."
    ordinary,
  row "EARLIER-HANDOVER-SAME-SESSION" "Die offene Erklärung wurde in derselben gemeinsamen Notarverhandlung einige Zeitmarken vor dem Abschluss übergeben und zugeordnet protokolliert."
    earlyOpen,
  row "EARLIER-HANDOVER-OTHER-SESSION" "Die vorliegende frühere Schriftübergabe wurde ausdrücklich einer anderen Verhandlung zugeordnet."
    (withSecondDeclaration (earlierWriting .openWriting .no)),
  row "EARLIER-SEALED-WRITING-AGE-OPEN" "Die verschlossene Schrift stammt aus derselben Verhandlung. Das Alter genau bei Übergabe blieb ungeklärt."
    earlySealed,
  row "EARLIER-SEALED-WRITING-AGE-ESTABLISHED" "Die verschlossene Schrift wurde früher in derselben Verhandlung überreicht und die Volljährigkeit war schon zu dieser Zeit belegt."
    earlySealedAdult,
  row "EARLIER-HANDOVER-DECLARATION-DEFECT" "Beim früheren inhaltlich maßgeblichen Vorgang war die erklärende Person bewusstlos. Bei Abschluss war das Bewusstsein wieder vorhanden."
    earlyUnconscious,
  row "COUNTERPARTY-AUTHORIZED" "Die nur als andere Vertragspartei beteiligte Person wird durch eine im konkreten Fall befugte Person vertreten."
    representedCounterparty,
  row "TESTATOR-REPRESENTED" "Die Erblasserin ist unbeschränkt geschäftsfähig, erklärt im konkreten Abschluss aber durch eine andere Person."
    representedTestator,
  row "TESTATOR-SEVENTEEN" "Die Erblasserin ist siebzehn Jahre alt und erklärt persönlich. Das höhere Alter für die unbeschränkte Geschäftsfähigkeit fehlt."
    minorTestator,
  row "TESTATOR-INCAPACITY-ADULT" "Die Erblasserin ist volljährig, erfüllt aber den eigenständigen Tatbestand von § 104 Nr. 2."
    incapableAdult,
  row "TESTATOR-TRANSIENT-DECLARATION-DEFECT" "Unbeschränkte Geschäftsfähigkeit ist festgestellt. Die einzelne Erklärung erfolgte in einem Zustand, der § 105 Absatz 2 erfüllt."
    transientDeclaration,
  row "SEPARATE-APPEARANCES" "Die zweite Seite war zu einem anderen Zeitpunkt anwesend."
    {ordinary with ordinary := some {minutes with second.present.atTime := 660}},
  row "MINOR-SEALED-WRITING" "Die minderjährige andere Vertragspartei übergibt eine verschlossene Schrift."
    sealedForMinor,
  row "MINOR-OPEN-WRITING" "Unter gesondert geprüften Voraussetzungen übergibt dieselbe andere Vertragsseite eine offene Schrift."
    openForMinor,
  row "NONREADER-HANDOVER" "Die zweite Seite übergibt eine offene Schrift, obwohl die einschlägige Unfähigkeit zu lesen festgestellt ist."
    nonReader,
  row "SHARED-MARRIAGE-DEED" "Zwei Ehegattinnen verbinden ihre erb- und güterrechtlichen Verträge in einer gemeinsamen formgerechten Urkunde."
    combined,
  row "SHARED-ENGAGEMENT-DEED" "Zwei Verlobte verbinden den Vertrag für ihre konkret beabsichtigte Ehe und den Erbvertrag in einer einzigen Urkunde."
    {combined with combined := some fianceForm},
  row "DIFFERENT-DOCUMENT" "Der Ehevertrag ist ordnungsgemäß beurkundet. Die Angabe zur gemeinsamen Urkunde verweist auf eine andere Niederschrift."
    differentRecord,
  row "AGREEMENT-FORM-OPEN" "Persönliche Beteiligung und Geschäftsfähigkeitsdaten sind vorhanden. Der Formweg der Verträge bleibt offen."
    {ordinary with ordinary := none,otherFormRoutesExcluded := .unknown}]

end Examples

def package : Package := ⟨"inheritance-contract-formation",
  "Persönlicher Abschluss, Geschäftsfähigkeit und Form des Erbvertrags nach §§ 2274–2276 BGB",Examples.cases⟩

end GermanLegalLean.BGB.InheritanceContractFormation
