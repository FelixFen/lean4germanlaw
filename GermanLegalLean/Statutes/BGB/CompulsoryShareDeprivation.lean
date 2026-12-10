import GermanLegalLean.Statutes.BGB.CompulsoryShareBasics
import GermanLegalLean.Statutes.BGB.OrdinaryTestamentForms
import GermanLegalLean.Statutes.BGB.PerformanceBreach

namespace GermanLegalLean.BGB.CompulsoryShareDeprivation

open CompulsoryShareBasics (ClaimKey EligibleClaimant fact gap emit)
open PerformanceBreach (Occurrence)

abbrev lifeSource := "bgb.2333.1.1.1.endeavour-against-the-life-of-a-protected-person"
abbrev offenceSource := "bgb.2333.1.1.2.felony-or-serious-intentional-misdemeanour-against-a-protected-person"
abbrev supportSource := "bgb.2333.1.1.3.malicious-breach-of-legally-owed-support-to-the-testator"
abbrev convictionSource := "bgb.2333.1.1.4.final-intentional-offence-conviction-without-probation-and-unreasonable-participation"
abbrev institutionSource := "bgb.2333.1.2.4.final-institutional-placement-for-a-similarly-grave-intentional-act"
abbrev relatedSource := "bgb.2333.2.1.corresponding-grounds-for-parent-and-spouse"
abbrev formSource := "bgb.2336.1.1.deprivation-must-be-made-by-a-testamentary-disposition"
abbrev groundsSource := "bgb.2336.2.1.ground-must-exist-at-execution-and-be-stated-in-the-disposition"
abbrev earlierCrimeSource := "bgb.2336.2.2.act-and-unreasonableness-must-exist-and-be-stated-in-criminal-case"
abbrev proofSource := "bgb.2336.3.1.burden-of-proof-on-the-person-asserting-deprivation"

structure Matter where
  claimant : EligibleClaimant
  opening : Occurrence
  deriving Repr

def Matter.scope (m : Matter) : ClaimKey := m.claimant.key

def Matter.subject (m : Matter) : String := m.claimant.subject

def Matter.beforeDeprivation (m : Matter) : Guard := .all [
  ({m.claimant with effectiveDeprivationOrUnworthiness := .no}).eligible,
  .check "Der für die Betrachtung des Pflichtteils maßgebliche Tod derselben Person ist bezeichnet"
    (!m.opening.name.isEmpty && m.opening.atTime == m.claimant.estate.fallAt),
  m.opening.observed m.claimant.estate.asOf "Erbfall für die konkret geprüfte Pflichtteilsposition" [formSource]]

def Matter.related (m : Matter) : Guard := .all [m.beforeDeprivation,
  match m.claimant.relation with
  | .parent _ | .survivingSpouse _ => .top
  | .descendant .. | .other => .bottom
  | .unknown => gap relatedSource "Die Eltern- oder Ehegattenstellung ist rechtlich dargelegt"
  | .disputed => fact relatedSource "Eltern- oder Ehegattenstellung ist streitig" .disputed]

/-- Positive Akten zu verschiedenen Vorgängen brauchen eine eindeutige Ereignisidentität. -/
def strictlyBefore (a b : Occurrence) (src label : String) : Guard :=
  if a.established == .yes && b.established == .yes && a.name == b.name then
    fact src "Rechtlich getrennte Vorgänge teilen widersprüchlich dieselbe Ereigniskennung" .disputed
  else if a.atTime == b.atTime then gap src label
  else .check label (a.atTime < b.atTime)

structure Conduct where
  claim : ClaimKey
  event : Occurrence
  actor : String
  factsAssignedToThisActor : Evidence := .unknown
  deriving Repr

def Conduct.bound (c : Conduct) (m : Matter) (src : String) : Guard := .all [
  .check "Der konkrete Vorgang ist diesem Pflichtteilsberechtigten und Nachlass zugeordnet"
    (c.claim == m.scope && c.actor == m.claimant.beneficiary.id && !c.event.name.isEmpty),
  c.event.observed m.claimant.estate.asOf "Das konkret bezeichnete Verhalten" [src],
  strictlyBefore c.event m.opening src "Das konkrete Verhalten liegt vor dem Erbfall",
  fact src "Genau dieses Verhalten ist der bezeichneten Person tatsächlich zurechenbar" c.factsAssignedToThisActor]

inductive VictimRelation where
  | testator
  | spouse (marriage : String) (legallyMarriedAtTheConduct : Evidence)
  | anotherDescendant (degree : Nat) (legallyRelatedAtTheConduct : Evidence)
  | similarlyClose (relation : String) (legallySimilarlyCloseAtTheConduct : Evidence)
  | outsideAfterReview | unknown | disputed
  deriving Repr

structure Victim where
  claimant : ClaimKey
  act : String
  person : String
  relation : VictimRelation
  deriving Repr

def Victim.protectedFor (v : Victim) (c : Conduct) (m : Matter) (src : String) : Guard := .all [
  .check "Das Ziel des Verhaltens gehört zum konkreten Vorgang und ist von der handelnden Person verschieden"
    (v.claimant == m.scope && v.act == c.event.name && !v.person.isEmpty && v.person != c.actor),
  match v.relation with
  | .testator => .check "Ziel des Verhaltens ist der konkrete Erblasser" (v.person == m.claimant.estate.decedent)
  | .spouse marriage legally => .all [
      .check "Ehegatte ist eindeutig als andere Person und anhand der bezeichneten Ehe erfasst"
        (v.person != m.claimant.estate.decedent && !marriage.isEmpty),
      fact src "Zum maßgeblichen Zeitpunkt war die Zielperson rechtlich mit dem Erblasser verheiratet" legally]
  | .anotherDescendant distance legally => .all [
      .check "Der andere Abkömmling ist eine verschiedene Person einer späteren Generation"
        (v.person != m.claimant.estate.decedent && 0 < distance),
      fact src "Dieser andere Abkömmling ist der rechtlich geprüften Abstammungslinie zugeordnet" legally]
  | .similarlyClose relation legally => .all [
      .check "Die konkrete persönliche Beziehung zum Erblasser ist bezeichnet"
        (v.person != m.claimant.estate.decedent && !relation.isEmpty),
      fact src "Die tatsächlich belegte Beziehung ist dem Erblasser rechtlich ähnlich nah" legally]
  | .outsideAfterReview => .bottom
  | .unknown => gap src "Die Zielperson fällt rechtlich unter eine der in § 2333 Abs. 1 Nr. 1 genannten Personengruppen"
  | .disputed => fact src "Die rechtliche Stellung der Zielperson ist konkret streitig" .disputed]

inductive SeriousOffence where
  | felony (qualifiesAsFelony : Evidence)
  | seriousMisdemeanour (qualifiesAsMisdemeanour intentionallyCommitted legallySerious : Evidence)
  | outsideAfterReview | unknown | disputed
  deriving Repr

def SeriousOffence.qualifies : SeriousOffence → Guard
  | .felony e => fact offenceSource "Der konkret gegen die geschützte Person gerichtete Vorgang ist als Verbrechen festgestellt" e
  | .seriousMisdemeanour kind intent severity => .all [
      fact offenceSource "Das konkrete Verhalten ist ein Vergehen" kind,
      fact offenceSource "Die legale Vorsatzbeurteilung bezieht sich auf genau dieses Vergehen" intent,
      fact offenceSource "Im konkret beurteilten Fall ist das vorsätzliche Vergehen schwer" severity]
  | .outsideAfterReview => .bottom
  | .unknown => gap offenceSource "Verbrechen oder schweres vorsätzliches Vergehen ist rechtlich eingeordnet"
  | .disputed => fact offenceSource "Einordnung des konkreten Delikts ist streitig" .disputed

structure Maintenance where
  claim : ClaimKey
  act : String
  duty : String
  obligee : String
  statutoryObligationInThisExtent : Evidence := .unknown
  breachedInThisExtent : Evidence := .unknown
  maliciousInThisCase : Evidence := .unknown
  deriving Repr

def Maintenance.breached (p : Maintenance) (c : Conduct) (m : Matter) : Guard := .all [
  .check "Gesetzliche Unterhaltspflicht, konkret zurechenbarer Vorgang und Erblasser als Empfänger sind gebunden"
    (p.claim == m.scope && p.act == c.event.name && p.obligee == m.claimant.estate.decedent && !p.duty.isEmpty),
  fact supportSource "Der Pflichtteilsberechtigte schuldet dem Erblasser gerade diesen Unterhalt gesetzlich" p.statutoryObligationInThisExtent,
  fact supportSource "Diese gesetzliche Unterhaltspflicht ist im bezeichneten Umfang tatsächlich verletzt" p.breachedInThisExtent,
  fact supportSource "Die konkrete gesetzliche Unterhaltspflicht ist böswillig verletzt" p.maliciousInThisCase]

structure Unreasonableness where
  claim : ClaimKey
  act : String
  reason : String
  arose : Occurrence
  unreasonablenessGroundsDueToThisAct : Evidence := .unknown
  participationLegallyUnreasonableForThisTestator : Evidence := .unknown
  deriving Repr

def Unreasonableness.bound (u : Unreasonableness) (c : Conduct) (m : Matter) (src : String) : Guard := .all [
  .check "Unzumutbarkeit ist für gerade diese Tat, diesen Nachlass und einen bezeichneten Sachgrund erklärt"
    (u.claim == m.scope && u.act == c.event.name && !u.reason.isEmpty && !u.arose.name.isEmpty),
  u.arose.observed m.claimant.estate.asOf "Der konkret bezeichnete Unzumutbarkeitsgrund" [src],
  strictlyBefore u.arose m.opening src "Der konkret beurteilte Unzumutbarkeitsgrund liegt bereits vor dem Erbfall",
  (if u.arose.name == c.event.name && u.arose.atTime != c.event.atTime && u.arose.established == .yes && c.event.established == .yes then
     fact src "Tat und Erkenntniszeitpunkt werden demselben Ereignis mit widersprüchlichen Daten zugeordnet" .disputed
   else .check "Der auf genau diese Tat gestützte Unzumutbarkeitsgrund liegt nicht vor der Tat"
     (c.event.atTime ≤ u.arose.atTime)),
  fact src "Die festgestellte Unzumutbarkeit beruht auf gerade dieser Tat" u.unreasonablenessGroundsDueToThisAct,
  fact src "Die konkrete Nachlassteilhabe ist gerade für den Erblasser rechtlich unzumutbar"
    u.participationLegallyUnreasonableForThisTestator]

inductive SentenceLength where
  | months (wholeLegalMonths : Nat)
  | differentMeasure (measure : String) (legallyAtLeastOneYear : Evidence)
  | unknown | disputed
  deriving Repr

def SentenceLength.oneYear : SentenceLength → Guard
  | .months n => .check s!"Die konkret verhängte Freiheitsstrafe von {n} Monaten erreicht mindestens ein Jahr" (12 ≤ n)
  | .differentMeasure label sufficient => .all [
      .check "Die festgestellte Strafe ist in einer tatsächlich ausgesprochenen Zeiteinheit bezeichnet" !label.isEmpty,
      fact convictionSource "Die konkret verhängte Freiheitsstrafe beträgt nach dem Strafurteil mindestens ein Jahr" sufficient]
  | .unknown => gap convictionSource "Die Dauer der konkret verhängten Freiheitsstrafe ist bestimmt"
  | .disputed => fact convictionSource "Die Dauer der konkret verhängten Freiheitsstrafe ist streitig" .disputed

inductive Institution where
  | psychiatricHospital | addictionTreatmentCentre | other | unknown | disputed
  deriving Repr

def Institution.covered : Institution → Guard
  | .psychiatricHospital | .addictionTreatmentCentre => .top
  | .other => .bottom
  | .unknown => gap institutionSource "Gerichtlich angeordnete psychiatrische Unterbringung oder Entziehungsanstalt ist eingeordnet"
  | .disputed => fact institutionSource "Die konkret gerichtlich angeordnete Einrichtung ist streitig" .disputed

structure Judgment where
  claim : ClaimKey
  act : String
  offender : String
  courtFile : String
  decided : Occurrence
  final : Occurrence
  finalStatusOfExactlyThisDecision : Evidence := .unknown
  legallyConnectedToThisOffense : Evidence := .unknown
  deriving Repr

def Judgment.operative (j : Judgment) (c : Conduct) (m : Matter) (src : String) : Guard := .all [
  .check "Gerichtliche Entscheidung und deren Rechtskraft gehören demselben Täter, Nachlass und exakt der angegebenen Tat"
    (j.claim == m.scope && j.act == c.event.name && j.offender == c.actor && !j.courtFile.isEmpty &&
      !j.decided.name.isEmpty && !j.final.name.isEmpty),
  j.decided.observed m.claimant.estate.asOf "Die konkrete strafgerichtliche Entscheidung" [src],
  j.final.observed m.claimant.estate.asOf "Eintritt der Rechtskraft gerade dieser Entscheidung" [src],
  strictlyBefore c.event j.decided src "Die zugeordnete Entscheidung ergeht nach der begründenden Tat",
  strictlyBefore c.event j.final src "Tat und Rechtskraft der darauf bezogenen Entscheidung sind verschiedene gesicherte Ereignisse",
  (if j.decided.name == m.opening.name && j.decided.established == .yes && m.opening.established == .yes then
     fact src "Der Erbfall und die konkret zugeordnete gerichtliche Entscheidung teilen dieselbe Ereigniskennung" .disputed
   else .top),
  (if j.decided.name == j.final.name && j.decided.atTime == j.final.atTime then .top
   else strictlyBefore j.decided j.final src "Die Reihenfolge von Entscheidung und Rechtskraft ist bestimmt"),
  (if j.final.name == m.opening.name && j.final.established == .yes && m.opening.established == .yes then
     fact src "Der Erbfall und die konkrete Rechtskraft teilen widersprüchlich dieselbe Ereigniskennung" .disputed
   else if j.final.atTime < m.opening.atTime then .top
   else gap src "Die rechtliche Bedeutung einer Rechtskraft erst am oder nach dem Erbfall ist für diesen Fall gesondert geprüft"),
  fact src "Die Entscheidung hat in diesem Umfang gerade wegen der bezeichneten Tat Rechtskraft erlangt" j.finalStatusOfExactlyThisDecision,
  fact src "Die rechtskräftige Entscheidung setzt die rechtlich einschlägige konkrete Tat voraus" j.legallyConnectedToThisOffense]

inductive Ground where
  | life (c : Conduct) (victim : Victim) (actuallyPursuedTheVictimsLife : Evidence)
  | offence (c : Conduct) (victim : Victim) (offence : SeriousOffence)
  | support (c : Conduct) (obligation : Maintenance)
  | conviction (c : Conduct) (unreasonable : Unreasonableness) (judgment : Judgment) (term : SentenceLength)
      (intentionalCriminalOffence noProbation : Evidence)
  | placement (c : Conduct) (unreasonable : Unreasonableness) (judgment : Judgment) (institution : Institution)
      (intentionalAct ofSimilarGravity : Evidence)
  deriving Repr

def Ground.conduct : Ground → Conduct
  | .life c .. | .offence c .. | .support c .. | .conviction c .. | .placement c .. => c

def Ground.source : Ground → String
  | .life .. => lifeSource
  | .offence .. => offenceSource
  | .support .. => supportSource
  | .conviction .. => convictionSource
  | .placement .. => institutionSource

def Ground.unreasonableness : Ground → Option Unreasonableness
  | .conviction _ u .. | .placement _ u .. => some u
  | _ => none

def Ground.initial (g : Ground) (m : Matter) : Guard := .all [m.beforeDeprivation,g.conduct.bound m g.source,
  match g with
  | .life c victim e => .all [victim.protectedFor c m lifeSource,
      fact lifeSource "Die Person hat dem konkret geschützten Menschen tatsächlich nach dem Leben getrachtet" e]
  | .offence c victim rating => .all [victim.protectedFor c m offenceSource,rating.qualifies]
  | .support c duty => duty.breached c m
  | .conviction c u _ _ intent _ => .all [u.bound c m convictionSource,
      fact convictionSource "Die eindeutig bezeichnete Straftat wurde vorsätzlich begangen" intent]
  | .placement c u _ _ intent serious => .all [u.bound c m institutionSource,
      fact institutionSource "Die eindeutig bezeichnete Tat wurde vorsätzlich begangen" intent,
      fact institutionSource "Die vorsätzliche Tat erreicht in der konkreten rechtlichen Beurteilung eine gleichartige Schwere" serious]]

def Ground.materiallyAvailable (g : Ground) (m : Matter) : Guard := .all [g.initial m,
  match g with
  | .conviction c _ judgment length _ probation => .all [
      judgment.operative c m convictionSource,length.oneYear,
      fact convictionSource "Die verhängte Freiheitsstrafe ist gerade nicht zur Bewährung ausgesetzt" probation]
  | .placement c _ judgment facility _ _ => .all [judgment.operative c m institutionSource,facility.covered]
  | _ => .top]

inductive Form where
  | ordinary (actual : OrdinaryTestamentForms.Review)
  | anotherTestamentaryForm (name : String) (document person act : String) (atExecution : Tick) (proved : Evidence)
  | notTestamentary | unknown | disputed

structure Disposition where
  claim : ClaimKey
  testator : String
  document : String
  clause : String
  extent : String
  executed : Occurrence
  form : Form
  directDeprivationIsOrderedInThisClause : Evidence := .unknown

def Disposition.bound (w : Disposition) (m : Matter) (src : String) : Guard := .all [m.beforeDeprivation,
  .check "Die konkrete Entziehungsklausel, ihr Umfang und der Errichtungsakt sind demselben Erblasser und Pflichtteil zugeordnet"
    (w.claim == m.scope && w.testator == m.claimant.estate.decedent && !w.document.isEmpty && !w.clause.isEmpty &&
      !w.extent.isEmpty && !w.executed.name.isEmpty),
  w.executed.observed m.claimant.estate.asOf "Errichtung gerade dieser Verfügung" [src],
  strictlyBefore w.executed m.opening src "Die konkret bezeichnete Verfügung wurde vor dem Erbfall errichtet"]

def Disposition.testamentaryForm (w : Disposition) (m : Matter) : Guard := .all [w.bound m formSource,
  match w.form with
  | .ordinary r => .all [
      .check "Die in Lean geprüfte Testamentsform bezieht sich auf genau dieses Testament, diesen Erblasser und diesen Errichtungszeitpunkt"
        (r.declaration.will.review.caseId == m.claimant.estate.id && r.declaration.will.id == w.document &&
          r.declaration.will.testator == w.testator && r.declaration.will.executed.time == some w.executed.atTime),
      r.capacityAndOrdinaryForm]
  | .anotherTestamentaryForm name doc person act atTime proved => .all [
      .check "Das einschlägig aufgenommene Formular gehört zur Urkunde und zum Errichtungsereignis dieser Verfügung"
        (!name.isEmpty && doc == w.document && person == w.testator && act == w.executed.name && atTime == w.executed.atTime),
      fact formSource "Die bezeichnete andere Form ist als wirksame letztwillige Verfügung in diesem Fall rechtlich geprüft" proved]
  | .notTestamentary => .bottom
  | .unknown => gap formSource "Eine formgerechte letztwillige Verfügung ist für genau diesen Akt festgestellt"
  | .disputed => fact formSource "Formgültigkeit der konkreten letztwilligen Verfügung ist streitig" .disputed]

structure GroundsStatement where
  claim : ClaimKey
  document : String
  clause : String
  extent : String
  execution : String
  conduct : String
  adequatelyIdentifiesTheGroundAtExecution : Evidence := .unknown
  statesThisCriminalAct : Evidence := .unknown
  statesThisUnreasonableness : Evidence := .unknown
  deriving Repr

def GroundsStatement.inScope (s : GroundsStatement) (w : Disposition) : Bool :=
  s.claim == w.claim && s.document == w.document && s.clause == w.clause && s.extent == w.extent && s.execution == w.executed.name

def GroundsStatement.sufficient (s : GroundsStatement) (w : Disposition) (m : Matter) (g : Ground) : Guard := .all [
  w.bound m groundsSource,g.initial m,
  .check "Die Angabe ist gerade diesem Errichtungsakt, dieser Klausel und dem bezeichneten Sachgrund zugeordnet"
    (s.inScope w && s.conduct == g.conduct.event.name),
  strictlyBefore g.conduct.event w.executed groundsSource "Der konkret angegebene Sachgrund besteht bei Errichtung bereits",
  match g.unreasonableness with
  | none => fact groundsSource "Dieser bei Errichtung tatsächlich bestehende Grund ist in der Verfügung rechtlich ausreichend angegeben"
      s.adequatelyIdentifiesTheGroundAtExecution
  | some reason => .all [
      strictlyBefore reason.arose w.executed earlierCrimeSource "Der auf die konkrete Tat gestützte Unzumutbarkeitsgrund liegt bereits bei Errichtung vor",
      fact earlierCrimeSource "Die bereits geschehene konkrete Tat ist in dieser Verfügung rechtlich ausreichend angegeben" s.statesThisCriminalAct,
      fact earlierCrimeSource "Die Unzumutbarkeit aus genau dieser Tat ist in der konkret bezeichneten Klausel rechtlich ausreichend angegeben"
        s.statesThisUnreasonableness]]

structure ProofAssertion where
  claim : ClaimKey
  document : String
  clause : String
  extent : String
  ground : String
  person : String
  asserted : Occurrence
  reliesOnThatDeprivation : Evidence := .unknown
  hasEstablishedThisGround : Evidence := .unknown
  deriving Repr

def ProofAssertion.applies (a : ProofAssertion) (w : Disposition) (m : Matter) (ground : String) : Guard := .all [
  w.bound m proofSource,
  .check "Die konkret bezeichnete Person beruft sich gerade auf diese Klausel, ihren Umfang und diesen Grund"
    (a.claim == w.claim && a.document == w.document && a.clause == w.clause && a.extent == w.extent && a.ground == ground &&
      !a.person.isEmpty && !a.asserted.name.isEmpty),
  a.asserted.observed m.claimant.estate.asOf "Geltendmachung der bestimmten Entziehung" [proofSource],
  strictlyBefore m.opening a.asserted proofSource "Die erbrechtliche Entziehung wird nach Eintritt des Erbfalls geltend gemacht",
  strictlyBefore w.executed a.asserted proofSource "Tatsächliche Errichtung und spätere Geltendmachung sind als getrennte Vorgänge belegt",
  fact proofSource "Genau diese Person macht die konkrete Entziehung gegen die Pflichtteilsforderung geltend" a.reliesOnThatDeprivation]

def ProofAssertion.establishedFor (a : ProofAssertion) (w : Disposition) (m : Matter) (ground : String) : Guard := .all [
  a.applies w m ground,fact proofSource "Der konkret zugeordnete Grund ist nach Beweis dieser Person rechtlich festgestellt" a.hasEstablishedThisGround]

structure Review where
  matter : Matter
  disposition : Disposition
  ground : Ground
  statement : GroundsStatement
  proof : Option ProofAssertion := none

def Review.candidateAtOpening (r : Review) : Guard := .all [
  r.disposition.testamentaryForm r.matter,r.ground.materiallyAvailable r.matter,
  r.statement.sufficient r.disposition r.matter r.ground,
  fact formSource "Die bezeichnete Verfügung ordnet in dieser Klausel eine rechtlich abschließend beurteilte Entziehung für genau diesen Pflichtteil an"
    r.disposition.directDeprivationIsOrderedInThisClause]

def Review.reliesOnEstablishedGround (r : Review) : Guard :=
  r.proof.elim (gap proofSource "Der für diesen Grund beweisbelastete Beteiligte und der maßgebliche Nachweis sind geprüft")
    (·.establishedFor r.disposition r.matter r.ground.conduct.event.name)

def Review.findings (r : Review) : List (Branch String) :=
  let m := r.matter
  let w := r.disposition
  let g := r.ground
  let subject := m.subject ++ " · " ++ w.document ++ " · " ++ w.clause ++ " · " ++ w.extent ++ " · " ++ g.conduct.event.name
  let p := r.proof.elim (gap proofSource "Eine konkret auf diese Entziehung gestützte Geltendmachung ist bezeichnet")
    (·.applies w m g.conduct.event.name)
  let actor := r.proof.elim "Die konkret geltend machende Person" (·.person)
  let atGround := if g.unreasonableness.isSome then earlierCrimeSource else groundsSource
  [emit "2333-identified-conduct-furnishes-one-material-deprivation-ground" subject
    "Für den konkret bezeichneten Pflichtteil ist der angegebene gesetzliche Entziehungsgrund materiell belegt."
    g.source (g.materiallyAvailable m) (some m.opening.atTime),
   emit "2333-corresponding-deprivation-grounds-for-parent-or-spouse" subject
    "Der gesetzliche Grund ist entsprechend für den konkret zugeordneten Eltern- oder Ehegattenpflichtteil einschlägig."
    relatedSource (.all [m.related,g.materiallyAvailable m]) (some m.opening.atTime),
   emit "2336-the-concrete-order-uses-a-testamentary-disposition" subject
    "Die bezeichnete Entziehungsklausel steht in einer für diesen Errichtungsakt geprüften letztwilligen Verfügung."
    formSource (w.testamentaryForm m) (some w.executed.atTime),
   emit "2336-required-ground-existed-at-execution-and-was-stated" subject
    "Die für diese gesetzliche Art der Entziehung maßgeblichen Tatsachen bestanden bei Errichtung und sind in dieser Klausel bezeichnet."
    atGround (r.statement.sufficient w m g) (some w.executed.atTime),
   emit "2336-burden-of-proof-on-the-party-asserting-this-clause" subject
    s!"{actor} trägt die Beweislast für den konkret geltend gemachten Entziehungsgrund."
    proofSource p (r.proof.map (·.asserted.atTime)),
   emit "2336-asserted-deprivation-ground-is-established-by-the-burdened-party" subject
    "Die Voraussetzungen der konkret geltend gemachten Entziehung nach §§ 2333 und 2336 einschließlich des zugeordneten Nachweises sind im geprüften Umfang belegt."
    proofSource (.all [r.candidateAtOpening,r.reliesOnEstablishedGround]) (r.proof.map (·.asserted.atTime))]

namespace Examples

open CompulsoryShareBasics.Examples (anna living probate)

private def file : Matter := ⟨anna,⟨"Tod Karl D85",probate.fallAt,.yes⟩⟩
private def record : Conduct := ⟨anna.key,⟨"festgestellter Vorgang T5",58,.yes⟩,anna.beneficiary.id,.yes⟩
private def namedTestator : Victim := ⟨anna.key,record.event.name,probate.decedent,.testator⟩
private def actualLife : Ground := .life record namedTestator .yes
private def closeVictim : Victim := {namedTestator with person := "Elena",relation := .similarlyClose "Nachgewiesene tatsächliche persönliche Beziehung" .yes}
private def spouseVictim : Victim := {namedTestator with person := "Klara",relation := .spouse "Eheakte EE18" .yes}
private def siblingVictim : Victim := {namedTestator with person := "Bea",relation := .anotherDescendant 1 .yes}
private def outsideVictim : Victim := {namedTestator with person := "Rein geschäftlicher Kontakt",relation := .outsideAfterReview}
private def felony : Ground := .offence record siblingVictim (.felony .yes)
private def misdemeanour : Ground := .offence record spouseVictim (.seriousMisdemeanour .yes .yes .yes)
private def lessSerious : Ground := .offence record spouseVictim (.seriousMisdemeanour .yes .yes .no)
private def maintenance : Maintenance := ⟨anna.key,record.event.name,"Gesetzliche Unterhaltspflicht U19",probate.decedent,.yes,.yes,.yes⟩
private def denial : Ground := .support record maintenance
private def notMalicious : Ground := .support record {maintenance with maliciousInThisCase := .no}
private def unacceptable : Unreasonableness := ⟨anna.key,record.event.name,"Konkret bezeichneter Grund G59",
  ⟨"Vorliegen des Unzumutbarkeitsgrunds A13",65,.yes⟩,.yes,.yes⟩
private def outcome : Judgment := ⟨anna.key,record.event.name,record.actor,"Strafverfahren D12",
  ⟨"Tatrichterliche Entscheidung Q37",114,.yes⟩,⟨"Rechtskraftvermerk G18",142,.yes⟩,.yes,.yes⟩
private def conviction : Ground := .conviction record unacceptable outcome (.months 12) .yes .yes
private def shorter : Ground := .conviction record unacceptable outcome (.months 11) .yes .yes
private def suspended : Ground := .conviction record unacceptable outcome (.months 14) .yes .no
private def placement : Ground := .placement record unacceptable outcome .psychiatricHospital .yes .yes
private def locationNotCovered : Ground := .placement record unacceptable outcome .other .yes .yes
private def finalityAtOpening : Ground :=
  .conviction record unacceptable {outcome with final.atTime := probate.fallAt} (.months 12) .yes .yes
private def laterUnreasonableness : Ground :=
  .conviction record {unacceptable with arose.atTime := 125} outcome (.months 12) .yes .yes
private def alienJudgment : Ground :=
  .conviction record unacceptable {outcome with act := "Andere Tat derselben Person"} (.months 12) .yes .yes
private def unreasonablenessAfterDeath : Ground :=
  .conviction record {unacceptable with arose.atTime := 180} outcome (.months 12) .yes .yes
private def finalitySharesAct : Ground :=
  .conviction record unacceptable {outcome with final.name := record.event.name} (.months 12) .yes .yes
private def judgmentSharesDeath : Ground :=
  .conviction record unacceptable {outcome with decided.name := file.opening.name} (.months 12) .yes .yes

private def will : TestamentaryDesignations.Will := ⟨⟨probate.id,"Konkret zugeordnete Verfügung",probate.asOf,.yes⟩,
  "Eigenhändiges Testament W17",probate.decedent,.at 91⟩
private def declaration : TestamentaryDesignations.Execution.Facts := ⟨will,.yes,.personal will.testator .yes⟩
private def clinical : TestamentaryCapacity.Assessment :=
  ⟨will.id,will.testator,91,some 54,⟨.noCoveredCauseAfterReview,.no,.no,.no,.no⟩⟩
private def handwritten : HandwrittenTestament.Review := ⟨declaration,clinical,.yes,.givenAndFamilyName .yes,.yes,
  ⟨.complete (Std.Time.PlainDate.ofYearMonthDayClip 1970 1 1),.unknown,.unknown,.unknown⟩,
  ⟨.complete "Eichenwald",.unknown,.unknown,.unknown⟩⟩
private def form : OrdinaryTestamentForms.Review := ⟨declaration,clinical,none,some handwritten⟩
private def clause : Disposition := ⟨anna.key,probate.decedent,will.id,"Klausel C67","Die bezeichnete Pflichtteilsposition",
  ⟨"Errichtung W17",91,.yes⟩,.ordinary form,.yes⟩
private def reasons : GroundsStatement :=
  ⟨anna.key,clause.document,clause.clause,clause.extent,clause.executed.name,record.event.name,.yes,.yes,.yes⟩
private def proof : ProofAssertion := ⟨anna.key,clause.document,clause.clause,clause.extent,record.event.name,"Die Erbin Beate",
  ⟨"Berufung auf Klausel im Verfahren P18",233,.yes⟩,.yes,.yes⟩
private def aliasedProof : ProofAssertion := {proof with asserted.name := clause.executed.name}
def reviewed : Review := ⟨file,clause,actualLife,reasons,some proof⟩
private def parentFile : Matter := {
  file with
  claimant := {anna with beneficiary := living "Elise",relation := .parent .yes} }
private def spouseFile : Matter :=
  let person := living "Karin"
  let family : IntestateSuccession.Family := {people := [person]}
  let spouse : IntestateSuccession.Spouse := {
    id := person.id
    existingMarriageAtFall := .yes
    divorceRequirements := .no
    decedentEntitledToAnnulment := .no }
  let relation := CompulsoryShareBasics.Relation.survivingSpouse ⟨probate,family,some spouse,.yes,[],[]⟩
  {file with claimant := {anna with beneficiary := person,relation := relation}}
private def respectiveOrder (relative : Matter) : Review :=
  let behavior := {record with claim := relative.scope,actor := relative.claimant.beneficiary.id}
  {reviewed with
    matter := relative
    disposition := {clause with claim := relative.scope}
    ground := .life behavior {namedTestator with claimant := relative.scope} .yes
    statement := {reasons with claim := relative.scope}
    proof := some {proof with claim := relative.scope}}
private def parentOrder := respectiveOrder parentFile
private def spouseOrder := respectiveOrder spouseFile
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxHeartbeats 65000000
set_option maxRecDepth 17000

theorem protected_targets_malign_support_violations_and_corresponding_parent_cases_are_distinguished :
    (actualLife.materiallyAvailable file).established &&
    ((Ground.life record closeVictim .yes).materiallyAvailable file).established &&
    ((Ground.life record outsideVictim .yes).materiallyAvailable file).established false &&
    (felony.materiallyAvailable file).established && (misdemeanour.materiallyAvailable file).established &&
    (lessSerious.materiallyAvailable file).established false && (denial.materiallyAvailable file).established &&
    (notMalicious.materiallyAvailable file).established false && parentOrder.matter.related.established &&
    parentOrder.candidateAtOpening.established && spouseOrder.matter.related.established &&
    spouseOrder.candidateAtOpening.established && file.related.established false := by decide +kernel

theorem conviction_benchmarks_and_the_required_earlier_statement_are_separately_corroborated :
    ({reviewed with ground := conviction}.candidateAtOpening).established &&
    ({reviewed with ground := placement}.candidateAtOpening).established &&
    (shorter.materiallyAvailable file).established false && (suspended.materiallyAvailable file).established false &&
    (alienJudgment.materiallyAvailable file).established false && (locationNotCovered.materiallyAvailable file).established false &&
    openGuard (finalityAtOpening.materiallyAvailable file) &&
    (laterUnreasonableness.materiallyAvailable file).established &&
    ({reviewed with ground := laterUnreasonableness}.candidateAtOpening).established false &&
    ({reviewed with ground := conviction,statement.statesThisUnreasonableness := .no}.candidateAtOpening).established false := by decide +kernel

theorem the_proof_burden_attaches_to_the_invoker_without_ruling_that_the_claim_was_proven :
    (proof.applies clause file record.event.name).established && reviewed.reliesOnEstablishedGround.established &&
    ({proof with hasEstablishedThisGround := .unknown}.applies clause file record.event.name).established &&
    openGuard ({reviewed with proof := some {proof with hasEstablishedThisGround := .unknown}}.reliesOnEstablishedGround) &&
    ({proof with document := "Anderes Testament"}.applies clause file record.event.name).established false &&
    ({reviewed with disposition.form := .notTestamentary}.candidateAtOpening).established false &&
    ({reviewed with statement.adequatelyIdentifiesTheGroundAtExecution := .no}.candidateAtOpening).established false := by decide +kernel

theorem material_criminal_grounds_and_assertions_require_a_coherent_event_history :
    (unreasonablenessAfterDeath.materiallyAvailable file).established false &&
    disputed (finalitySharesAct.materiallyAvailable file) && disputed (judgmentSharesDeath.materiallyAvailable file) &&
    disputed (aliasedProof.applies clause file record.event.name) := by decide +kernel

private def row (id description : String) (r : Review) : PackageCase :=
  ⟨"CSDP-" ++ id,description,r.findings,some r.matter.claimant.estate.asOf,[],
   ["Die Voraussetzungen des jeweiligen Entziehungsgrundes, seine Angabe bei Errichtung und die Beweislast werden für genau den bezeichneten Ausschnitt beurteilt. Die mögliche Verzeihung wird eigenständig geprüft."]⟩

def cases : List PackageCase := [
  row "ENDANGERING-THE-TESTATORS-LIFE" "Die Beteiligte hat nach dem festgestellten und im eigenhändigen Testament angegebenen Grund dem Erblasser nach dem Leben getrachtet." reviewed,
  row "SIMILARLY-CLOSE-PERSON" "Das belegte Verhalten betrifft eine tatsächlich und rechtlich ähnlich nahestehende Person." {reviewed with ground := .life record closeVictim .yes},
  row "PERSON-OUTSIDE-PROTECTED-GROUP" "Die geschädigte Person gehört nach dem rechtlichen Befund zu keiner gesetzlich geschützten Personengruppe." {reviewed with ground := .life record outsideVictim .yes},
  row "FELONY-AGAINST-ANOTHER-DESCENDANT" "Der festgestellte Sachverhalt ist ein Verbrechen gegen einen anderen rechtlichen Abkömmling." {reviewed with ground := felony},
  row "SERIOUS-INTENTIONAL-MISDEMEANOUR" "Die rechtlich bestätigte Tat war ein schweres vorsätzliches Vergehen gegen den Ehegatten des Erblassers." {reviewed with ground := misdemeanour},
  row "MISDEMEANOUR-LACKS-REQUIRED-GRAVITY" "Das gerichtlich eingeordnete vorsätzliche Vergehen gegen den Ehegatten erreicht die erforderliche Schwere nicht." {reviewed with ground := lessSerious},
  row "MALICIOUSLY-BREACHED-LEGAL-MAINTENANCE" "Gerade die gegenüber dem Erblasser gesetzlich bestehende Unterhaltsverpflichtung wird böswillig verletzt." {reviewed with ground := denial},
  row "NO-MALICE-ON-MAINTENANCE" "Die gesetzliche Pflicht gegenüber dem Erblasser ist verletzt. Böswilligkeit ist positiv ausgeschlossen." {reviewed with ground := notMalicious},
  row "ONE-YEAR-WITHOUT-PROBATION" "Die gesetzlich erforderliche Tat und Unzumutbarkeit liegen bei Errichtung vor. Die zugehörige Strafe ohne Bewährung erreicht genau ein Jahr und wird erst nach Errichtung, aber vor dem Erbfall rechtskräftig." {reviewed with ground := conviction},
  row "BELOW-ONE-YEAR" "Die rechtskräftige Strafentscheidung betrifft die richtige Tat, bleibt aber mit elf Monaten unter der gesetzlichen Dauer." {reviewed with ground := shorter},
  row "PROBATION-GRANTED" "Die für dieselbe vorsätzliche Tat ausgesprochene Strafe ist ausgesetzt." {reviewed with ground := suspended},
  row "SAME-TIME-MARK-OF-DEATH-AND-FINALITY" "Rechtskraft und Erbfall sind auf derselben Zeitmarke erfasst. Eine fachlich hinreichende Zuordnung fehlt." {reviewed with ground := finalityAtOpening},
  row "LATER-UNREASONABLENESS" "Die Tat war schon bei Errichtung geschehen. Der belegte Unzumutbarkeitsgrund lag erst später vor." {reviewed with ground := laterUnreasonableness},
  row "UNREASONABLENESS-FIRST-AROSE-AFTER-DEATH" "Der konkret angegebene Unzumutbarkeitsgrund lag laut eindeutiger Ereignisakte erstmals nach dem Erbfall vor." {reviewed with ground := unreasonablenessAfterDeath},
  row "SAME-ID-CRIMINAL-ACT-AND-FINALITY" "Tat und spätere Rechtskraft tragen mit zwei gesicherten Zeiten die gleiche Ereigniskennung." {reviewed with ground := finalitySharesAct},
  row "SAME-ID-DEATH-AND-CRIMINAL-JUDGMENT" "Das konkrete Urteil und der spätere Erbfall benutzen dieselbe Ereigniskennung." {reviewed with ground := judgmentSharesDeath},
  row "CRIMINAL-JUDGMENT-FOR-ANOTHER-ACT" "Eine rechtskräftige Verurteilung derselben Person gehört nach der konkret bezeichneten Akte zu einer anderen Tat." {reviewed with ground := alienJudgment},
  row "PLACEMENT-FOR-SIMILARLY-GRAVE-INTENTIONAL-ACT" "Gerade wegen der vergleichbar schweren vorsätzlichen Tat liegt eine rechtskräftige Anordnung der Unterbringung in einem psychiatrischen Krankenhaus vor." {reviewed with ground := placement},
  row "INSTITUTION-OUTSIDE-THE-STATUTE" "Die rechtskräftige Anordnung betrifft eine andere Form der Unterbringung als die gesetzlich bezeichneten Einrichtungen." {reviewed with ground := locationNotCovered},
  row "CORRESPONDING-PARENT-CLAIM" "Gegenüber der ursprünglich pflichtteilsberechtigten Mutter wird der auf denselben Beurteilungsschritten festgestellte gesetzliche Entziehungsgrund entsprechend geprüft." parentOrder,
  row "CORRESPONDING-SPOUSE-CLAIM" "Die belegte Ehe besteht beim Erbfall ohne Scheidungs- oder Aufhebungsvoraussetzungen. Der entsprechende Entziehungsgrund gegenüber der Ehegattin ist festgestellt." spouseOrder,
  row "NO-TESTAMENTARY-INSTRUMENT" "Der konkrete Grund wird behauptet, die bezeichnete Erklärung erfüllt nach dem Formbefund keine letztwillige Verfügung." {reviewed with disposition.form := .notTestamentary},
  row "NO-SUFFICIENT-STATEMENT-IN-THE-INSTRUMENT" "Der materielle Sachgrund ist belegt. Die einschlägige Erklärung nennt ihn nicht rechtlich ausreichend." {reviewed with statement.adequatelyIdentifiesTheGroundAtExecution := .no},
  row "BURDEN-OF-PROOF-WITHOUT-PROOF" "Die Erbin beruft sich konkret auf diese Entziehungsklausel. Die Feststellung des Beweisergebnisses für sie ist noch offen." {reviewed with proof := some {proof with hasEstablishedThisGround := .unknown}},
  row "PROOF-ASSERTION-SHARES-EXECUTION-ID" "Dieselbe Kennung erfasst die frühere Errichtung und die erst nach dem Erbfall erfolgte Geltendmachung." {reviewed with proof := some aliasedProof}]

end Examples

def package : Package := ⟨"compulsory-share-deprivation","Pflichtteilsentziehung, Form und Beweislast nach §§ 2333 und 2336 BGB",Examples.cases⟩

end GermanLegalLean.BGB.CompulsoryShareDeprivation
