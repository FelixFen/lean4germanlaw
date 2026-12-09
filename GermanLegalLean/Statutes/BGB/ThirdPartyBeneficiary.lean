import GermanLegalLean.Statutes.BGB.PerformanceBreach
import GermanLegalLean.Statutes.BGB.Receipt

namespace GermanLegalLean.BGB.ThirdPartyBeneficiary

open PerformanceBreach (Occurrence Record)

abbrev directSource := "bgb.328.1.1.direct-right"
abbrev intentSource := "bgb.328.2.1.determine-beneficiary-right"
abbrev startSource := "bgb.328.2.1.determine-start-and-conditions"
abbrev reservedSource := "bgb.328.2.1.determine-joint-reservation"
abbrev assumptionSource := "bgb.329.1.fulfilment-without-debt-assumption"
abbrev annuitySource := "bgb.330.1.annuity"
abbrev giftSource := "bgb.330.2.gift-with-imposed-performance"
abbrev transferSource := "bgb.330.2.estate-transfer-compensation"
abbrev deathSource := "bgb.331.1.1.acquisition-on-death"
abbrev unbornSource := "bgb.331.2.1.death-before-birth"
abbrev testamentSource := "bgb.332.1.reserved-testamentary-substitution"
abbrev rejectionSource := "bgb.333.1.rejection-and-acquisition-fiction"
abbrev defenseSource := "bgb.334.1.defenses-from-the-contract"
abbrev demandSource := "bgb.335.1.promisee-can-demand-to-third-party"
abbrev contractReading := "bgb.157.1.good-faith-and-usage"
abbrev accessSource := "bgb.130.1.1.absence-and-receipt"

private def premise (label : String) (value : Evidence) (source : String) : Guard := .fact label value [source]
private def interpretation (label : String) (value : Evidence) (source : String) : Guard :=
  .atom ⟨label, value, .interpretation, [source, contractReading]⟩

structure Key where
  contract : String
  promise : String
  promisor : String
  promisee : String
  beneficiary : String
  deriving BEq, Repr

structure Contract where
  key : Key
  concludedAt : Tick
  asOf : Tick
  applicableText : Evidence := .unknown
  operativePromise : Evidence := .unknown
  performanceToBeneficiary : Evidence := .unknown
  deriving Repr

def Contract.scope (c : Contract) (source : String) : Guard := .all [
  premise "Gepinnte BGB-Fassung ist zeitlich auf dieses Versprechen anwendbar" c.applicableText source,
  .check "Vertrag, Leistung und drei voneinander verschiedene beteiligte Personen sind bezeichnet"
    (!c.key.contract.isEmpty && !c.key.promise.isEmpty && !c.key.promisor.isEmpty && !c.key.promisee.isEmpty &&
      !c.key.beneficiary.isEmpty && c.key.promisor != c.key.promisee && c.key.promisor != c.key.beneficiary &&
        c.key.promisee != c.key.beneficiary),
  .check s!"Vertragsschluss t={c.concludedAt} bis Bewertung t={c.asOf}" (c.concludedAt ≤ c.asOf),
  premise "Das Leistungsversprechen in diesem Vertrag kam wirksam zustande" c.operativePromise source,
  premise "Die konkret bezeichnete Leistung ist dem bezeichneten Dritten zugedacht"
    c.performanceToBeneficiary source]

private def Contract.finding (c : Contract) (id : String) (sources : List String) (outcome : String)
    (guard : Guard) (eventAt : Option Tick := none) : Branch String :=
  ⟨id, sources, c.key.promise, outcome, guard, eventAt⟩

inductive Reading (α : Type) where
  | established (result : α) (grounds : String)
  | noneEstablished
  | unknown
  | disputed
  deriving Repr

def Reading.value? : Reading α → Option α
  | .established result _ => some result
  | _ => none

def Reading.absent (r : Reading α) (label source : String) : Guard :=
  interpretation label (match r with
    | .established .. => .no | .noneEstablished => .yes | .unknown => .unknown | .disputed => .disputed) source

def Reading.guard (r : Reading α) (label source : String) (accept : α → Bool) : Guard :=
  match r with
  | .established result why =>
    if why.isEmpty then interpretation s!"Begründung fehlt: {label}" .unknown source
    else interpretation s!"{label}, festgestellte Grundlage: {why}" (if accept result then .yes else .no) source
  | .noneEstablished => interpretation label .no source
  | .unknown => interpretation label .unknown source
  | .disputed => interpretation label .disputed source

structure Interpretation (α : Type) where
  special : Reading α := .unknown
  circumstances : Reading α := .unknown
  legallyRelevantDoubt : Evidence := .unknown
  deriving Repr

def Interpretation.noSpecial (i : Interpretation α) (source : String) : Guard :=
  i.special.absent "Die Parteien trafen insoweit keine besondere Bestimmung" source

def Interpretation.onlyAmbiguous (i : Interpretation α) (source : String) : Guard :=
  .all [i.noSpecial source, i.circumstances.absent "Vertragszweck und andere Umstände legen keine Lösung fest" source,
    interpretation "Der anerkannte Zweifelsfall dieser Auslegungsregel liegt vor" i.legallyRelevantDoubt source]

def Interpretation.fromContract (i : Interpretation α) (source : String) (test : α → Bool) : Guard := .any [
  i.special.guard "Besondere Bestimmung trägt die geprüfte Auslegung" source test,
  .all [i.noSpecial source, i.circumstances.guard "Vertragszweck oder andere Umstände tragen die geprüfte Auslegung" source test]]

structure Fulfilment where
  beneficiaryIsCreditorOfPromisee : Evidence := .unknown
  promisedSatisfaction : Evidence := .unknown
  assumedThatDebt : Evidence := .unknown
  deriving Repr

structure TransactionTypes where
  fulfilment : Fulfilment := {}
  annuityPaymentToBeneficiary : Evidence := .unknown
  gratuitousTransfer : Evidence := .unknown
  performanceImposedOnDoneeForBeneficiary : Evidence := .unknown
  estateOrFarmTakenOver : Evidence := .unknown
  acquirerPromisedCompensationForBeneficiary : Evidence := .unknown
  deriving Repr

def TransactionTypes.fulfilmentWithoutAssumption (t : TransactionTypes) : Guard := .all [
  premise "Der Dritte ist Gläubiger des Versprechensempfängers aus der bezeichneten Schuld"
    t.fulfilment.beneficiaryIsCreditorOfPromisee assumptionSource,
  premise "Versprechender hat die Befriedigung gerade dieses Gläubigers versprochen"
    t.fulfilment.promisedSatisfaction assumptionSource,
  .deny (premise "Versprechender übernimmt diese Schuld selbst" t.fulfilment.assumedThatDebt assumptionSource)]

def TransactionTypes.proRoutes (t : TransactionTypes) : List (String × String × Guard) := [
  ("annuity", annuitySource, premise "Leibrentenvertrag sieht Zahlung dieser Leibrente an den Dritten vor"
    t.annuityPaymentToBeneficiary annuitySource),
  ("gratuitous", giftSource, .all [premise "Der Versprechende ist Bedachter einer unentgeltlichen Zuwendung"
    t.gratuitousTransfer giftSource, premise "Dem Bedachten wurde gerade diese Leistung an den Dritten auferlegt"
    t.performanceImposedOnDoneeForBeneficiary giftSource]),
  ("transfer", transferSource, .all [premise "Der Versprechende ist Übernehmer eines Vermögens oder Guts"
    t.estateOrFarmTakenOver transferSource, premise "Er versprach diese Leistung an den Dritten zur Abfindung"
    t.acquirerPromisedCompensationForBeneficiary transferSource])]

structure IntentFacts where
  reading : Interpretation Bool := {}
  types : TransactionTypes := {}
  deriving Repr

def IntentFacts.affirmative (f : IntentFacts) : Guard := .any [
  f.reading.fromContract intentSource id,
  .all [f.reading.onlyAmbiguous intentSource, .any (f.types.proRoutes.map (fun (_, _, guard) => guard))]]

def IntentFacts.negative (f : IntentFacts) : Guard := .any [
  f.reading.fromContract intentSource (!·),
  .all [f.reading.onlyAmbiguous intentSource, f.types.fulfilmentWithoutAssumption]]

def IntentFacts.basisForOwnRight (f : IntentFacts) : Guard :=
  let positive := f.affirmative
  let negative := f.negative
  if positive.established && negative.established then
    interpretation "Gegenläufige Auslegungsbefunde über das eigene Recht" .disputed intentSource
  else .all [positive, .deny negative]

def intentRules (c : Contract) (f : IntentFacts) : List (Branch String) :=
  let scope := c.scope intentSource
  let right := f.reading.fromContract intentSource id
  let excludes := f.reading.fromContract intentSource (!·)
  let fromDoubt := f.reading.onlyAmbiguous intentSource
  [c.finding "own-right-from-contract-reading" [directSource, intentSource]
    "Die besondere Bestimmung oder die rechtlich gewürdigten Umstände tragen ein eigenes Recht des Dritten."
    (.all [scope, right]),
   c.finding "no-own-right-from-contract-reading" [intentSource]
    "Die besondere Bestimmung oder die rechtlich gewürdigten Umstände schließen ein eigenes Recht des Dritten aus."
    (.all [scope, excludes]),
   c.finding "fulfilment-doubt-militates-against-own-right" [assumptionSource]
    "Für die Erfüllungsübernahme greift die Zweifelsregel gegen ein eigenes Recht des Dritten."
    (.all [scope, fromDoubt, f.types.fulfilmentWithoutAssumption]),
   c.finding "incompatible-interpretive-candidates" [intentSource]
    "Zwei belegte Auslegungswege ergeben zur selben Leistung gegenläufige Ergebnisse. Die Berechtigung bleibt klärungsbedürftig."
    (.all [scope, f.affirmative, f.negative])] ++
  f.types.proRoutes.map (fun (id, source, route) =>
    c.finding s!"{id}-doubt-supports-own-right" [source]
      "Die für dieses Geschäft belegte Zweifelsregel stützt ein eigenes Recht des Dritten."
      (.all [scope, fromDoubt, route]))

inductive StartingPoint where
  | atContract | condition (id : String) | atDeath
  deriving Repr

structure LifeEvent where
  person : String
  occurrence : Occurrence
  deriving Repr

def LifeEvent.bound (e : LifeEvent) (person : String) (horizon : Tick) (label source : String) : Guard :=
  .all [.check s!"{label} betrifft genau {person}" (e.person == person && !e.occurrence.name.isEmpty),
    e.occurrence.observed horizon label [source]]

inductive BirthRecord where
  | born (event : LifeEvent)
  | notYetBorn (person : String) (through : Tick) (verified : Evidence)
  | unknown | disputed
  deriving Repr

def BirthRecord.laterThan (b : BirthRecord) (person : String) (time asOf : Tick) : Guard :=
  let label := s!"Geburt von {person} im Verhältnis zum Tod bei t={time}"
  match b with
  | .unknown => premise label .unknown unbornSource
  | .disputed => premise label .disputed unbornSource
  | .born event =>
    if event.person != person || asOf < event.occurrence.atTime then premise label .unknown unbornSource
    else match event.occurrence.established with
      | .yes => .all [event.bound person asOf "Geburt" unbornSource,
          .check "Tod liegt zeitlich vor der Geburt" (time < event.occurrence.atTime)]
      | .disputed => premise label .disputed unbornSource
      | _ => premise label .unknown unbornSource
  | .notYetBorn identified through verified =>
    if identified != person || through < time || asOf < through then premise label .unknown unbornSource
    else
      let supported := if verified == .no && time < through then .unknown else verified
      premise s!"Dritter ist bis zum belegten Zeitpunkt t={through} noch nicht geboren" supported unbornSource

structure LifeFacts where
  performanceAgreedForAfterDeath : Evidence := .unknown
  death : Record LifeEvent := {}
  birth : BirthRecord := .unknown
  deriving Repr

def LifeFacts.testDeath (f : LifeFacts) (c : Contract) (source : String) (ordered : Tick → Guard) : Guard :=
  f.death.guard "Tod des Versprechensempfängers und anwendbare Ereignisfolge" [source] (fun death =>
    let t := death.occurrence.atTime
    .all [death.bound c.key.promisee c.asOf "Tod des Versprechensempfängers" source,
      .check "Tod liegt frühestens bei Abschluss dieses Vertrags" (c.concludedAt ≤ t), ordered t])

structure ConditionEvent where
  key : Key
  id : String
  occurrence : Occurrence
  fulfillsAtThisTime : Evidence := .unknown
  deriving Repr

structure HolderAtTime where
  key : Key
  time : Tick
  rightCanBelongToBeneficiary : Evidence := .unknown
  deriving Repr

structure TimingFacts where
  reading : Interpretation StartingPoint := {}
  condition : Record ConditionEvent := {}
  capacity : Option HolderAtTime := none
  life : LifeFacts := {}
  deriving Repr

private def TimingFacts.deathTiming (f : TimingFacts) : Guard :=
  .all [f.reading.onlyAmbiguous deathSource,
    premise "Leistung an den Dritten wurde für die Zeit nach dem Tod des Versprechensempfängers vereinbart"
      f.life.performanceAgreedForAfterDeath deathSource]

private def TimingFacts.timeOption (f : TimingFacts) (c : Contract)
    (candidate : StartingPoint) : Option Tick × Guard :=
  match candidate with
  | .atContract => (some c.concludedAt, .top)
  | .atDeath => (f.life.death.selected.map (·.occurrence.atTime), f.life.testDeath c deathSource (fun _ => .top))
  | .condition id =>
    let witnessed := f.condition.guard s!"Rechtlicher Eintritt genau der vereinbarten Voraussetzung {id}"
      [startSource] (fun e => .all [
        .check "Voraussetzung ist genau dieser Leistung und Bedingung zugeordnet" (!id.isEmpty && e.key == c.key && e.id == id),
        e.occurrence.observed c.asOf "Bedingungs- oder Voraussetzungseintritt" [startSource],
        .check "Bedingungseintritt wirkt frühestens bei Vertragsschluss" (c.concludedAt ≤ e.occurrence.atTime),
        premise "Bezeichnete Voraussetzung ist ab diesem Zeitpunkt rechtlich eingetreten" e.fulfillsAtThisTime startSource])
    (f.condition.selected.map (·.occurrence.atTime), witnessed)

private def TimingFacts.capableOn (f : TimingFacts) (c : Contract) (time : Option Tick) : Guard :=
  match time with
  | none => premise "Möglichkeit des Rechtserwerbs am noch festzustellenden Zeitpunkt" .unknown startSource
  | some t =>
    match f.capacity with
    | some capacity =>
      if capacity.key != c.key || capacity.time != t then
        premise "Rechtlich einschlägiger Erwerbsbefund für diesen Dritten und Zeitpunkt" .unknown startSource
      else premise s!"Gerade dieser Dritte kann das Recht bei t={t} rechtlich erwerben"
        capacity.rightCanBelongToBeneficiary startSource
    | none => premise "Rechtlich einschlägiger Erwerbsbefund für diesen Dritten und Zeitpunkt" .unknown startSource

private def TimingFacts.acquisitionCandidate (f : TimingFacts) (c : Contract) (i : IntentFacts)
    (id source : String) (point : Option StartingPoint) (reading : Guard) : Branch String :=
  let (time, dateEvidence) := match point with
    | some start => f.timeOption c start
    | none => (none, premise "Konkreter Anknüpfungspunkt des Rechtserwerbs" .unknown source)
  let when := if source == deathSource then "mit dem belegten Tod des Versprechensempfängers"
    else "mit dem nach der Vertragsauslegung maßgeblichen Ereignis"
  c.finding ("acquisition-" ++ id) [directSource, source] s!"Für den ursprünglich bezeichneten Dritten trägt die Erwerbsregel den Erwerb {when}. Eine Ersetzung zum Erwerbszeitpunkt wird gesondert geprüft."
    (.all [c.scope source, i.basisForOwnRight, reading, dateEvidence, f.capableOn c time]) time

def TimingFacts.acquisitions (f : TimingFacts) (c : Contract) (i : IntentFacts) : List (Branch String) := [
  f.acquisitionCandidate c i "special" startSource f.reading.special.value?
    (f.reading.special.guard "Besondere Bestimmung legt den Anknüpfungspunkt fest" startSource (fun _ => true)),
  f.acquisitionCandidate c i "circumstances" startSource f.reading.circumstances.value?
    (.all [f.reading.noSpecial startSource,
      f.reading.circumstances.guard "Vertragszweck oder andere Umstände legen den Anknüpfungspunkt fest" startSource (fun _ => true)]),
  f.acquisitionCandidate c i "on-death-in-doubt" deathSource (some .atDeath) f.deathTiming]

def TimingFacts.acquiredAt (f : TimingFacts) (c : Contract) (i : IntentFacts) : Option Tick :=
  match (supportedBranches (f.acquisitions c i)).filterMap (·.eventAt) |>.eraseDups with
  | [time] => some time
  | _ => none

inductive ChangeKind where
  | withdrawal | amendment
  deriving Repr

def ChangeKind.label : ChangeKind → String
  | .withdrawal => "Aufhebung" | .amendment => "Änderung"

def ChangeKind.id : ChangeKind → String
  | .withdrawal => "withdrawal" | .amendment => "amendment"

structure JointReservation where
  withdrawal : Interpretation Bool := {}
  amendment : Interpretation Bool := {}
  deriving Repr

def JointReservation.forKind (r : JointReservation) : ChangeKind → Interpretation Bool
  | .withdrawal => r.withdrawal | .amendment => r.amendment

def reservationRules (c : Contract) (r : JointReservation) : List (Branch String) :=
  [.withdrawal, .amendment].flatMap fun kind =>
    let reading := r.forKind kind
    [c.finding s!"joint-reservation-{kind.id}" [reservedSource]
      s!"Die Parteien behielten sich {kind.label} ohne Zustimmung des Dritten vor."
      (.all [c.scope reservedSource, reading.fromContract reservedSource id]),
     c.finding s!"no-joint-reservation-{kind.id}" [reservedSource]
      s!"Ein Vorbehalt der {kind.label} durch die Parteien ohne Zustimmung des Dritten ist ausdrücklich ausgeschlossen."
      (.all [c.scope reservedSource, reading.fromContract reservedSource (!·)])]

structure ProposedChange where
  key : Key
  kind : ChangeKind
  atTime : Tick
  concernsThisPromise : Evidence := .unknown
  reservedPowerForThisChange : Evidence := .unknown
  deriving Repr

def posthumousChangeRules (c : Contract) (f : LifeFacts) (change : ProposedChange) : List (Branch String) :=
  let affected := Guard.all [c.scope unbornSource,
    premise "Leistungsversprechen ist auf die Zeit nach dem Tod des Versprechensempfängers gerichtet"
      f.performanceAgreedForAfterDeath unbornSource,
    .check "Geprüfte beabsichtigte Änderung betrifft dieses Versprechen bis zum Bewertungszeitpunkt"
      (change.key == c.key && change.atTime ≤ c.asOf),
    premise s!"Geprüfte {change.kind.label} soll für diese Leistung rechtlich wirken" change.concernsThisPromise unbornSource,
    f.testDeath c unbornSource (fun death => .all [
      .check "Die geprüfte Änderung liegt nach dem Tod" (death < change.atTime),
      f.birth.laterThan c.key.beneficiary death c.asOf])]
  let reserved := premise s!"Vorbehaltene Befugnis erfasst diese {change.kind.label} nach dem Tod"
    change.reservedPowerForThisChange unbornSource
  [c.finding "posthumous-change-needs-reserved-power" [unbornSource]
     "Weil der Versprechensempfänger vor der Geburt des Dritten starb, setzt diese nachträgliche Aufhebung oder Änderung einen Vorbehalt voraus."
     affected (some change.atTime),
   c.finding "posthumous-change-barred-without-reservation" [unbornSource]
     "Diese Aufhebung oder Änderung ist nach § 331 Abs. 2 mangels Vorbehalt ausgeschlossen."
     (.all [affected, .deny reserved]) (some change.atTime),
   c.finding "posthumous-change-reservation-condition-met" [unbornSource]
     "Die konkrete nachträgliche Änderung erfüllt die Vorbehaltsvoraussetzung. Ihre weitere Wirksamkeit wird gesondert beurteilt."
     (.all [affected, reserved]) (some change.atTime)]

structure SubstitutionPermission where
  key : Key
  promiseeReservedSubstitution : Evidence := .unknown
  withoutPromisorConsent : Evidence := .unknown
  permittedByTestament : Interpretation Bool := {}
  deriving Repr

def SubstitutionPermission.qualifies (s : SubstitutionPermission) (c : Contract) : Guard := .all [
  c.scope testamentSource,
  .check "Der Vorbehalt gehört genau zu diesem Versprechen und zu seinem Empfänger" (s.key == c.key),
  premise "Der Versprechensempfänger behielt sich vor, an Stelle des bezeichneten Dritten einen anderen zu setzen"
    s.promiseeReservedSubstitution testamentSource,
  premise "Auswechslung ist ohne Zustimmung des Versprechenden vorbehalten" s.withoutPromisorConsent testamentSource]

def SubstitutionPermission.byTestament (s : SubstitutionPermission) (c : Contract) : Guard := .all [
  s.qualifies c, .any [s.permittedByTestament.fromContract testamentSource id,
    s.permittedByTestament.onlyAmbiguous testamentSource]]

inductive DispositionKind where
  | will | inheritanceContract | other | unknown | disputed
  deriving Repr

def DispositionKind.ofDeath : DispositionKind → Evidence
  | .will | .inheritanceContract => .yes
  | .other => .no | .unknown => .unknown | .disputed => .disputed

structure TestamentaryAct where
  key : Key
  issuer : String
  replacement : String
  declaration : Occurrence
  effectiveAt : Tick
  isOperativeSubstitution : Evidence := .unknown
  form : DispositionKind := .unknown
  deriving Repr

def TestamentaryAct.applicable (a : TestamentaryAct) (c : Contract) (life : LifeFacts) (cutoff : Tick) : Guard := .all [
  .check "Verfügung bezeichnet dieselbe Leistung, den Inhaber des Vorbehalts und eine andere dritte Person"
    (a.key == c.key && a.issuer == c.key.promisee && !a.replacement.isEmpty &&
      a.replacement != c.key.beneficiary && a.replacement != c.key.promisor && a.replacement != c.key.promisee &&
      !a.declaration.name.isEmpty),
  a.declaration.observed c.asOf "Getroffene Verfügung von Todes wegen" [testamentSource],
  premise s!"Die bezeichnete Form {repr a.form} ist eine Verfügung von Todes wegen" a.form.ofDeath testamentSource,
  .check "Behauptete Ersetzung liegt bis zum jeweiligen Bezugspunkt" (a.effectiveAt ≤ cutoff),
  life.testDeath c testamentSource (fun death => .check
    "Verfügung vor dem Tod errichtet, Auswechslung frühestens beim Tod wirksam"
    (a.declaration.atTime < death && death ≤ a.effectiveAt)),
  premise "Verfügung ist nach Form, Inhalt und sonstigen Voraussetzungen als konkrete Ersetzung wirksam"
    a.isOperativeSubstitution testamentSource]

structure SubstitutionFacts where
  permission : Option SubstitutionPermission := none
  acts : Record TestamentaryAct := {}
  deriving Repr

def SubstitutionFacts.effectiveBy (f : SubstitutionFacts) (c : Contract) (life : LifeFacts) (cutoff : Tick) : Guard :=
  f.acts.guard "Wirksame testamentarische Ersetzung des im Vertrag bezeichneten Dritten" [testamentSource] fun a =>
    .all [a.applicable c life cutoff,
      match f.permission with
      | none => premise "Wirksamer Vorbehalt der testamentarischen Ersetzung" .unknown testamentSource
      | some permission => permission.byTestament c]

def substitutionRules (c : Contract) (life : LifeFacts) (f : SubstitutionFacts) : List (Branch String) :=
  let permission := match f.permission with
    | none => premise "Ersetzungsvorbehalt des Versprechensempfängers" .unknown testamentSource
    | some permission => permission.byTestament c
  let shortcut := match f.permission with
    | none => premise "Rechtlich einschlägiger Zweifelsfall des testamentarischen Wegs" .unknown testamentSource
    | some permission => .all [permission.qualifies c, permission.permittedByTestament.onlyAmbiguous testamentSource]
  let name := f.acts.selected.map (·.replacement) |>.getD "der bezeichnete Ersatzbegünstigte"
  [c.finding "testamentary-substitution-route-in-doubt" [testamentSource]
     "Der Vorbehalt umfasst im belegten Zweifelsfall die Ersetzung durch Verfügung von Todes wegen." shortcut,
   c.finding "testamentary-substitution-route-permitted" [testamentSource]
     "Der Versprechensempfänger darf die Ersetzungsbefugnis durch Verfügung von Todes wegen ausüben." permission,
   c.finding "testamentary-substitution-takes-effect" [testamentSource]
     s!"Die wirksame Verfügung bestimmt {name} anstelle des ursprünglich bezeichneten Dritten. Der Rechtserwerb der Ersatzperson ist gesondert zu prüfen."
     (f.effectiveBy c life c.asOf) (f.acts.selected.map (·.effectiveAt))]

inductive Access where
  | verified (time : Tick) (qualifies : Evidence)
  | fromReceipt (receipt : Receipt.Case)
  | unknown
  | disputed
  deriving Repr

structure Rejection where
  key : Key
  declarant : String
  addressee : String
  made : Occurrence
  access : Access := .unknown
  legallyOperativeDeclaration : Evidence := .unknown
  noOtherLossOfRight : Evidence := .unknown
  deriving Repr

def Rejection.initialTime (r : Rejection) : Option Tick :=
  match r.access with
  | .verified time _ => some time
  | .fromReceipt ledger => (ledger.toStamp? r.made.name r.addressee).map (·.time)
  | .unknown | .disputed => none

def Rejection.receipt (r : Rejection) (through : Tick) : Guard :=
  match r.access with
  | .verified _ qualifies => premise "Wirksamer Zugang beim richtigen Empfänger ist verfahrensunabhängig belegt"
      qualifies rejectionSource
  | .fromReceipt ledger =>
    let explicitlyAbsent := through ≤ ledger.asOf && (Receipt.Case.findings { ledger with asOf := through }).any
      (fun branch => branch.id == "receipt-no-effect-by" && branch.supported)
    .all [
      .check "Empfangsakte betrifft dieselbe Erklärung, deren Abgabedatum und den richtigen Empfänger"
        (ledger.declaration == r.made.name && ledger.addressee == r.addressee && ledger.madeAt == r.made.atTime),
      premise "Zugangsbewertung nach §§ 130 und 131 trägt den ersten einschlägigen Zugang"
        (if explicitlyAbsent then .no else if r.initialTime.isSome then .yes else .unknown) accessSource]
  | .unknown => premise "Erster wirksamer Zugang der Zurückweisung" .unknown rejectionSource
  | .disputed => premise "Erster wirksamer Zugang der Zurückweisung" .disputed rejectionSource

structure History where
  rejection : Record Rejection := {}
  replacement : SubstitutionFacts := {}
  deriving Repr

def History.originalAcquisitions (h : History) (c : Contract) (t : TimingFacts)
    (i : IntentFacts) : List (Branch String) :=
  (t.acquisitions c i).map (fun candidate =>
    let remainsDesignated := match candidate.eventAt with
      | some atTime => .deny (h.replacement.effectiveBy c t.life atTime)
      | none => premise "Bisherige Bezeichnung des Dritten zum Erwerbszeitpunkt" .unknown testamentSource
    { candidate with
      id := "original-" ++ candidate.id
      sources := candidate.sources ++ [testamentSource]
      outcome := "Der bezeichnete Dritte hat das eigene Recht zum geprüften Zeitpunkt erworben."
      guard := .all [candidate.guard, remainsDesignated] })

def History.acquiredAt (h : History) (c : Contract) (t : TimingFacts) (i : IntentFacts) : Option Tick :=
  match (supportedBranches (h.originalAcquisitions c t i)).filterMap (·.eventAt) |>.eraseDups with
  | [time] => some time
  | _ => none

private def History.noReplacementBeforeReceipt (h : History) (c : Contract) (life : LifeFacts)
    (time : Tick) : Guard :=
  let replacement := h.replacement.effectiveBy c life time
  if replacement.established && h.replacement.acts.selected.any (fun act => act.effectiveAt == time) then
    premise "Zurückweisung und Ersetzung sind zeitgleich. Der Vorrang ist in der Akte ungeklärt"
      .unknown rejectionSource
  else .deny replacement

def History.rejectionAt (h : History) (c : Contract) (t : TimingFacts) (i : IntentFacts) : Guard :=
  h.rejection.guard "Wirksame Zurückweisung des konkreten bereits erworbenen Rechts" [rejectionSource] fun r =>
    .all [
      .check "Dritter weist genau dieses Recht gegenüber dem Versprechenden zurück"
        (r.key == c.key && r.declarant == c.key.beneficiary && r.addressee == c.key.promisor && !r.made.name.isEmpty),
      r.made.observed c.asOf "Tatsächlich abgegebene Zurückweisung" [rejectionSource],
      premise "Aussage ist als wirksame Zurückweisung des konkreten eigenen Rechts eingeordnet"
        r.legallyOperativeDeclaration rejectionSource,
      premise "Der Dritte verlor das bezeichnete Recht vor Wirksamwerden der Zurückweisung nicht aus einem anderen Grund"
        r.noOtherLossOfRight rejectionSource,
      r.receipt c.asOf,
      .any ((h.originalAcquisitions c t i).map (fun branch => .all [branch.guard,
        match r.initialTime, branch.eventAt with
        | some time, some acquired => .all [
            .check s!"Recht bereits bei Zugang t={time} erworben; Zugang nach Abgabe und bis zur Bewertung"
              (acquired ≤ time && r.made.atTime ≤ time && time ≤ c.asOf),
            h.noReplacementBeforeReceipt c t.life time]
        | _, _ => premise "Wirksamer Zugang in Bezug auf den festgestellten Erwerbszeitpunkt" .unknown rejectionSource]))]

def History.effectiveOriginal (h : History) (c : Contract) (t : TimingFacts) (i : IntentFacts) : Guard := .all [
  .any ((h.originalAcquisitions c t i).map (·.guard)),
  .deny (h.rejectionAt c t i), .deny (h.replacement.effectiveBy c t.life c.asOf)]

def rejectionRules (c : Contract) (t : TimingFacts) (i : IntentFacts) (h : History) : List (Branch String) :=
  let reject := h.rejectionAt c t i
  let reached := h.rejection.selected.bind (·.initialTime)
  [c.finding "rejection-reached-promisor" [rejectionSource]
    "Die wirksame Zurückweisung wurde dem Versprechenden gegenüber erklärt."
    reject reached,
   c.finding "rejected-right-deemed-never-acquired" [rejectionSource]
    "Das historische Erwerbsereignis bleibt festgehalten. Seit der Zurückweisung gilt das Recht als nicht erworben."
    reject (h.acquiredAt c t i),
   c.finding "original-right-currently-effective" [directSource, rejectionSource, testamentSource]
    "Das im Modell erworbene Recht des ursprünglichen Dritten besteht im betrachteten Verlauf der Zurückweisung und Ersetzung weiter."
    (h.effectiveOriginal c t i) (h.acquiredAt c t i)]

structure Defense where
  key : Key
  id : String
  assertedBy : String
  target : String
  materialFrom : Tick
  followsFromThisContract : Evidence := .unknown
  extendsToThisPerformance : Evidence := .unknown
  available : Evidence := .unknown
  deriving Repr

def defenseRule (c : Contract) (i : IntentFacts) (t : TimingFacts) (h : History) (d : Defense) : Branch String :=
  c.finding "defense-from-this-contract-against-beneficiary" [defenseSource]
    s!"Die aus diesem Vertrag folgende Einwendung {d.id} steht dem Versprechenden gegenüber dem Dritten hinsichtlich der bezeichneten Leistung zu."
    (.all [c.scope defenseSource, h.effectiveOriginal c t i,
      .check "Einwendung erfasst genau diesen Vertrag, die Leistung und den beteiligten Dritten"
        (d.key == c.key && !d.id.isEmpty && d.assertedBy == c.key.promisor && d.target == c.key.beneficiary),
      .check "Diese Einwendung ist bis zum Bewertungszeitpunkt rechtlich erheblich geworden" (d.materialFrom ≤ c.asOf),
      premise "Einwendung folgt gerade aus dem Vertrag, aus dem der Dritte sein Recht herleitet"
        d.followsFromThisContract defenseSource,
      premise "Einwendung greift hinsichtlich der vom Dritten bestimmten Vertragsleistung" d.extendsToThisPerformance defenseSource,
      premise "Versprechender kann diese Einwendung im bezeichneten Umfang geltend machen" d.available defenseSource])
    (some d.materialFrom)

structure DemandFacts where
  key : Key
  claimant : String
  payee : String
  reading : Interpretation Bool := {}
  standing : Evidence := .unknown
  owedAtAssessment : Evidence := .unknown
  deriving Repr

def demandRules (c : Contract) (i : IntentFacts) (t : TimingFacts) (h : History) (f : DemandFacts) : List (Branch String) :=
  let rule := Guard.any [f.reading.fromContract demandSource id,
    .all [f.reading.noSpecial demandSource,
      f.reading.circumstances.absent "Die gewürdigten Vertragsumstände ergeben keinen entgegenstehenden Willen" demandSource]]
  let common := Guard.all [c.scope demandSource,
    .check "Versprechensempfänger verlangt die konkrete Leistung desselben Versprechenden an den Dritten"
      (f.key == c.key && f.claimant == c.key.promisee && f.payee == c.key.beneficiary),
    premise "Versprechensempfänger ist in dieser Rolle im maßgeblichen Zeitpunkt berechtigt" f.standing demandSource,
    premise "Das Leistungsversprechen an den bezeichneten Dritten besteht im bezeichneten Umfang fort"
      f.owedAtAssessment demandSource,
    .deny (h.replacement.effectiveBy c t.life c.asOf), rule]
  [c.finding "promisee-demands-performance-to-beneficiary" [demandSource]
     "Der Versprechensempfänger kann die geschuldete Leistung an den Dritten verlangen." common,
   c.finding "promisee-demand-alongside-effective-beneficiary-right" [demandSource]
     "Das Forderungsrecht des Versprechensempfängers besteht für diese Leistung neben dem weiterhin wirksamen eigenen Recht des Dritten."
     (.all [common, h.effectiveOriginal c t i])]


namespace Examples

open PerformanceBreach.Examples (absentRecord recorded occurred)

def contract : Contract := ⟨⟨"Vertrag K", "Leistungsversprechen L", "Versprechender S",
  "Versprechensempfänger E", "Dritter D"⟩, 10, 60, .yes, .yes, .yes⟩

private def exact (value : α) (grounds : String) : Interpretation α :=
  { special := .established value grounds }

private def doubt : Interpretation α := ⟨.noneEstablished, .noneEstablished, .yes⟩

private def supportedByPurpose (value : α) (grounds : String) : Interpretation α :=
  { special := .noneEstablished, circumstances := .established value grounds }

private def typesOther : TransactionTypes := ⟨⟨.no, .no, .no⟩, .no, .no, .no, .no, .no⟩

def grants : IntentFacts := ⟨exact true "Besonders vereinbartes Bezugsrecht", typesOther⟩
def noGrant : IntentFacts := ⟨exact false "Nur tatsächlicher Leistungsempfang zugesagt", typesOther⟩

def onlyFulfils : IntentFacts := ⟨doubt, { typesOther with fulfilment := ⟨.yes, .yes, .no⟩ }⟩
def annuity : IntentFacts := ⟨doubt, { typesOther with annuityPaymentToBeneficiary := .yes }⟩

def gift : IntentFacts := ⟨doubt, {
  typesOther with
  gratuitousTransfer := .yes
  performanceImposedOnDoneeForBeneficiary := .yes }⟩

def settlement : IntentFacts := ⟨doubt, {
  typesOther with
  estateOrFarmTakenOver := .yes
  acquirerPromisedCompensationForBeneficiary := .yes }⟩

def qualifiedAssumption : IntentFacts := {
  onlyFulfils with types := { onlyFulfils.types with fulfilment := ⟨.yes, .yes, .yes⟩ } }

def qualifiedClash : IntentFacts := {
  onlyFulfils with types := { onlyFulfils.types with annuityPaymentToBeneficiary := .yes } }

def immediate : TimingFacts := {
  reading := exact .atContract "Erwerb sofort mit Vertragsschluss"
  capacity := some ⟨contract.key, 10, .yes⟩ }

def conditional : TimingFacts := {
  reading := supportedByPurpose (.condition "Abnahme A") "Der Anspruch setzt die vertraglich bestimmte Abnahme voraus."
  condition := recorded ⟨contract.key, "Abnahme A", occurred "Abnahme" 22, .yes⟩
  capacity := some ⟨contract.key, 22, .yes⟩ }

def deathLife : LifeFacts := {
  performanceAgreedForAfterDeath := .yes
  death := recorded ⟨contract.key.promisee, occurred "Tod des Versprechensempfängers" 30⟩
  birth := .born ⟨contract.key.beneficiary, occurred "Geburt des Dritten" 5⟩ }

def deathBeforeBirth : LifeFacts := {
  deathLife with birth := .born ⟨contract.key.beneficiary, occurred "Geburt des Dritten nach dem Todesfall" 40⟩ }

def onDeath : TimingFacts := {
  reading := doubt
  capacity := some ⟨contract.key, 30, .yes⟩
  life := deathLife }

def reserves : JointReservation := {
  withdrawal := supportedByPurpose false "Auslegung ergibt ausdrücklich keinen Aufhebungsvorbehalt."
  amendment := supportedByPurpose true "Abgestufte Änderungsbefugnis der Vertragspartner ohne Zustimmung des Dritten." }

def afterDeath : ProposedChange := ⟨contract.key, .amendment, 45, .yes, .no⟩

def testamentPermission : SubstitutionPermission := ⟨contract.key, .yes, .yes, doubt⟩

def testamentAct : TestamentaryAct := ⟨contract.key, contract.key.promisee, "Dritter F",
  occurred "Testament mit konkreter Ersetzung" 25, 30, .yes, .will⟩

def testament : SubstitutionFacts := ⟨some testamentPermission, recorded testamentAct⟩

def emptyHistory : History := ⟨absentRecord, ⟨none, absentRecord⟩⟩

def receipt : Receipt.Case := {
  Receipt.Examples.normal with
  declaration := "Zurückweisung Z"
  addressee := contract.key.promisor
  madeAt := 23
  asOf := 60
  deliveries := [{ time := 35, reachedControl := .yes, ordinaryKnowledgePossible := .yes }] }

def refusal : Rejection := ⟨contract.key, contract.key.beneficiary, contract.key.promisor,
  occurred "Zurückweisung Z" 23, .fromReceipt receipt, .yes, .yes⟩

def rejected : History := { emptyHistory with rejection := recorded refusal }

def wrongAddressee : History := {
  emptyHistory with rejection := recorded { refusal with addressee := contract.key.promisee } }

def exactReceipted (time : Tick) : History := {
  emptyHistory with rejection := recorded { refusal with access := .verified time .yes } }

def defense : Defense := ⟨contract.key, "Vertraglicher Einwand W", contract.key.promisor,
  contract.key.beneficiary, 24, .yes, .yes, .yes⟩

def demand : DemandFacts := ⟨contract.key, contract.key.promisee, contract.key.beneficiary,
  ⟨.noneEstablished, .noneEstablished, .unknown⟩, .yes, .yes⟩

def status (rules : List (Branch String)) (id : String) : Option Evidence :=
  (rules.find? (·.id == id)).map fun branch =>
    if branch.supported then .yes else if branch.guard.established false then .no else .unknown

def timeOf (rules : List (Branch String)) (id : String) : Option Tick :=
  (rules.find? (fun branch => branch.id == id && branch.supported)).bind (·.eventAt)

set_option maxHeartbeats 3200000

theorem rightIntentAndTimeAreSeparate :
    contract.concludedAt = 10 ∧ immediate.acquiredAt contract grants = some 10 ∧
    conditional.acquiredAt contract grants = some 22 ∧
    (TimingFacts.acquiredAt { conditional with condition := absentRecord } contract grants) = none ∧
    status (intentRules contract noGrant) "no-own-right-from-contract-reading" = some .yes ∧
    immediate.acquiredAt contract noGrant = none := by decide

theorem jointReserveIsScopedToTheInterpretedPower :
    status (reservationRules contract reserves) "joint-reservation-amendment" = some .yes ∧
    status (reservationRules contract reserves) "joint-reservation-withdrawal" = some .no ∧
    status (reservationRules contract reserves) "no-joint-reservation-withdrawal" = some .yes := by decide

theorem doubtRulesDependOnTheirStatutoryFacts :
    status (intentRules contract onlyFulfils) "fulfilment-doubt-militates-against-own-right" = some .yes ∧
    status (intentRules contract qualifiedAssumption) "fulfilment-doubt-militates-against-own-right" = some .no ∧
    status (intentRules contract { onlyFulfils with reading := grants.reading })
      "fulfilment-doubt-militates-against-own-right" = some .no ∧
    status (intentRules contract { annuity with reading := { doubt with legallyRelevantDoubt := .unknown } })
      "annuity-doubt-supports-own-right" = some .unknown ∧
    status (intentRules contract annuity) "annuity-doubt-supports-own-right" = some .yes ∧
    status (intentRules contract gift) "gratuitous-doubt-supports-own-right" = some .yes ∧
    status (intentRules contract settlement) "transfer-doubt-supports-own-right" = some .yes ∧
    status (intentRules contract { settlement with types := { settlement.types with acquirerPromisedCompensationForBeneficiary := .no } })
      "transfer-doubt-supports-own-right" = some .no ∧
    status (intentRules contract qualifiedClash) "incompatible-interpretive-candidates" = some .yes ∧
    immediate.acquiredAt contract qualifiedClash = none ∧
    status (immediate.acquisitions contract qualifiedClash) "acquisition-special" = some .unknown := by decide

theorem deathRuleDeterminesTimingRatherThanMaturity :
    timeOf (onDeath.acquisitions contract grants) "acquisition-on-death-in-doubt" = some 30 ∧
    onDeath.acquiredAt { contract with asOf := 29 } grants = none ∧
    onDeath.acquiredAt contract noGrant = none ∧
    (TimingFacts.acquiredAt { onDeath with capacity := none } contract grants) = none ∧
    immediate.acquiredAt { contract with asOf := 29 } grants = some 10 := by decide

theorem deathBeforeBirthNeedsItsOwnTimeAndReservation :
    status (posthumousChangeRules contract deathBeforeBirth afterDeath) "posthumous-change-barred-without-reservation" = some .yes ∧
    status (posthumousChangeRules contract deathBeforeBirth { afterDeath with reservedPowerForThisChange := .yes })
      "posthumous-change-reservation-condition-met" = some .yes ∧
    status (posthumousChangeRules contract deathBeforeBirth { afterDeath with atTime := 28 })
      "posthumous-change-needs-reserved-power" = some .no ∧
    status (posthumousChangeRules contract { deathLife with birth := .born ⟨contract.key.beneficiary,
      occurred "Geburt vor dem Todesfall" 20⟩ } afterDeath) "posthumous-change-needs-reserved-power" = some .no ∧
    status (posthumousChangeRules contract { deathLife with birth := .notYetBorn contract.key.beneficiary 50 .no }
      afterDeath) "posthumous-change-needs-reserved-power" = some .unknown := by decide

theorem testamentaryReservationIsDistinctFromExercise :
    status (substitutionRules contract deathLife { testament with acts := absentRecord })
      "testamentary-substitution-route-in-doubt" = some .yes ∧
    status (substitutionRules contract deathLife { testament with acts := absentRecord })
      "testamentary-substitution-takes-effect" = some .no ∧
    timeOf (substitutionRules contract deathLife testament) "testamentary-substitution-takes-effect" = some 30 ∧
    timeOf (substitutionRules contract deathLife { testament with acts := recorded { testamentAct with
      form := .inheritanceContract } }) "testamentary-substitution-takes-effect" = some 30 ∧
    status (substitutionRules contract deathLife { testament with permission := some { testamentPermission with
      withoutPromisorConsent := .no } }) "testamentary-substitution-takes-effect" = some .no ∧
    status (substitutionRules contract deathLife { testament with permission := some { testamentPermission with
      permittedByTestament := exact false "Testament ausdrücklich ausgeschlossen." } })
      "testamentary-substitution-takes-effect" = some .no ∧
    (History.acquiredAt { emptyHistory with replacement := testament } contract onDeath grants) = none := by decide

theorem rejectionIsAddressedAndTakesEffectOnItsOwnTimeline :
    timeOf (rejectionRules contract immediate grants rejected) "rejection-reached-promisor" = some 35 ∧
    timeOf (rejectionRules contract immediate grants rejected) "rejected-right-deemed-never-acquired" = some 10 ∧
    status (rejectionRules contract immediate grants rejected) "original-right-currently-effective" = some .no ∧
    status (rejectionRules contract immediate grants wrongAddressee) "rejected-right-deemed-never-acquired" = some .no ∧
    status (rejectionRules contract onDeath grants (exactReceipted 25))
      "rejected-right-deemed-never-acquired" = some .no ∧
    status (rejectionRules contract immediate grants { rejected with rejection := recorded { refusal with
      access := .fromReceipt { receipt with deliveryHistoryClosed := .unknown } } })
      "rejected-right-deemed-never-acquired" = some .unknown ∧
    status (rejectionRules contract immediate grants { rejected with rejection := recorded { refusal with
      access := .fromReceipt { receipt with deliveries := [] } } })
      "rejected-right-deemed-never-acquired" = some .no ∧
    status (rejectionRules contract { immediate with life := deathLife } grants { rejected with replacement := testament })
      "rejected-right-deemed-never-acquired" = some .no := by decide

theorem onlyDefensesOfThisPromiseReachTheBeneficiary :
    (defenseRule contract grants immediate emptyHistory defense).supported = true ∧
    (defenseRule contract grants immediate emptyHistory { defense with key := { contract.key with contract := "Vertrag H" } }).guard.established false = true ∧
    (defenseRule contract grants immediate emptyHistory { defense with followsFromThisContract := .no }).guard.established false = true ∧
    !(defenseRule contract grants immediate emptyHistory { defense with extendsToThisPerformance := .unknown }).supported := by decide

theorem promiseeDemandDoesNotDependOnABeneficiaryRight :
    status (demandRules contract grants immediate emptyHistory demand) "promisee-demand-alongside-effective-beneficiary-right" = some .yes ∧
    status (demandRules contract onlyFulfils immediate emptyHistory demand) "promisee-demands-performance-to-beneficiary" = some .yes ∧
    status (demandRules contract grants immediate rejected demand) "promisee-demands-performance-to-beneficiary" = some .yes ∧
    status (demandRules contract grants immediate emptyHistory { demand with payee := contract.key.promisee })
      "promisee-demands-performance-to-beneficiary" = some .no ∧
    status (demandRules contract grants immediate emptyHistory { demand with reading := exact false "Abweichende Parteiabrede" })
      "promisee-demands-performance-to-beneficiary" = some .no := by decide

private def demo (id description : String) (c : Contract) (rules : List (Branch String))
    (issues : List String := []) : PackageCase :=
  ⟨"tpb-" ++ id, description, rules, some c.asOf, [], issues⟩

private def acquisitionCase (id description : String) (c : Contract) (i : IntentFacts)
    (t : TimingFacts) (h : History := emptyHistory) : PackageCase :=
  demo id description c (intentRules c i ++ t.acquisitions c i ++ h.originalAcquisitions c t i ++ rejectionRules c t i h)

private def interpretCase (id description : String) (i : IntentFacts) : PackageCase :=
  acquisitionCase id description contract i immediate

private def changeCase (id description : String) (life : LifeFacts) (change : ProposedChange) : PackageCase :=
  demo id description contract (posthumousChangeRules contract life change)

private def substitutionCase (id description : String) (facts : SubstitutionFacts) : PackageCase :=
  demo id description contract (substitutionRules contract deathLife facts ++
    (History.originalAcquisitions { emptyHistory with replacement := facts } contract onDeath grants))

private def demandCase (id description : String) (intent : IntentFacts) (f : DemandFacts := demand)
    (h : History := emptyHistory) : PackageCase :=
  demo id description contract (demandRules contract intent immediate h f)

def cases : List PackageCase := [
  interpretCase "direct" "Eine besondere Bestimmung gibt dem Dritten ein eigenes Recht ab Vertragsschluss bei t10." grants,
  interpretCase "unequal" "Besonders vereinbart ist nur die Leistung an den bestimmten Dritten. Er selbst erwirbt kein Forderungsrecht." noGrant,
  acquisitionCase "conditional" "Der Vertragszweck setzt eine näher bestimmte Abnahme voraus. Diese ist bei t22 belegt."
    contract { grants with reading := supportedByPurpose true "Vertragszweck ist eigenständig einklagbarer Leistungsbezug." } conditional,
  acquisitionCase "conditional-open" "Die Anlage enthält noch keinen bestätigten Eintritt gerade der vereinbarten Abnahme."
    contract grants { conditional with condition := {} },
  demo "joint-reservation" "Die begründete Auslegung trägt eine Änderungsbefugnis der Vertragspartner ohne Zustimmung des Dritten. Die Befugnis zur Aufhebung ist ausgeschlossen."
    contract (reservationRules contract reserves),
  interpretCase "fulfilment" "Befriedigung eines Gläubigers des anderen Vertragsteils ohne Übernahme der Schuld. Die Würdigung bestätigt einen Zweifelsfall." onlyFulfils,
  interpretCase "assumed-debt" "Der Versprechende übernimmt die Schuld. Der Zweig der Erfüllungsübernahme greift nicht." qualifiedAssumption,
  interpretCase "fulfilment-special" "Der Vertrag räumt trotz Erfüllungsübernahme ausdrücklich ein eigenes Recht des Gläubigers ein."
    { onlyFulfils with reading := grants.reading },
  interpretCase "annuity" "Leibrentenvertrag mit vereinbarter Rentenzahlung an den Dritten. Die Würdigung bestätigt einen Zweifelsfall." annuity,
  interpretCase "annuity-proof-open" "Leibrentenvertrag mit Zahlung an den Dritten. Die Unterlagen lassen offen, ob ein rechtlich relevanter Zweifelsfall vorliegt."
    { annuity with reading := { doubt with legallyRelevantDoubt := .unknown } },
  interpretCase "gift" "Der unentgeltlich Begünstigte hat eine ihm auferlegte Leistung an den Dritten zu bewirken. Die Würdigung bejaht den Zweifelsfall." gift,
  interpretCase "settlement" "Der Gutsübernehmer verspricht dem Dritten die bezeichnete Leistung zur Abfindung. Die Würdigung bejaht den Zweifelsfall." settlement,
  interpretCase "settlement-other-purpose" "Die Leistung für den Dritten dient ausdrücklich keinem Abfindungszweck."
    { settlement with types := { settlement.types with acquirerPromisedCompensationForBeneficiary := .no } },
  interpretCase "competing-characterisation" "Künstlicher Aktenstresstest. Dieselbe Leistung wird gleichzeitig als Erfüllungsübernahme und als angeordnete Leibrentenzahlung in einem rechtlichen Zweifelsfall ausgewiesen." qualifiedClash,
  acquisitionCase "death-later-performance" "Der bereits geborene Dritte soll die Leistung erst nach dem Tod des Versprechensempfängers erhalten. Bei t30 stirbt der Empfänger. Der Rechtsbeginn ist auslegungsbedürftig."
    contract grants onDeath,
  acquisitionCase "death-before-event" "Bewertung bei t29 vor dem in der synthetischen Chronik für t30 vorgesehenen Tod." { contract with asOf := 29 } grants onDeath,
  acquisitionCase "death-earlier-acquisition" "Der Vertrag bestimmt für die erst nach dem Tod zu erbringende Leistung einen sofortigen Rechtserwerb. Der Versprechensempfänger lebt bei t29."
    { contract with asOf := 29 } grants { immediate with life := deathLife },
  acquisitionCase "death-no-own-right" "Die Leistung soll nach dem Tod stattfinden. Vertragsauslegung schließt ein eigenes Recht des Dritten aus."
    contract noGrant onDeath,
  acquisitionCase "death-capacity-open" "Der Versprechensempfänger stirbt vor der Geburt. Die rechtliche Erwerbsfähigkeit des noch nicht geborenen Dritten ist nicht festgestellt."
    contract grants { onDeath with life := deathBeforeBirth, capacity := none },
  changeCase "postdeath-barred" "Tod bei t30 vor der Geburt bei t40. Für die spätere Änderung ist ein einschlägiger Vorbehalt ausdrücklich ausgeschlossen."
    deathBeforeBirth afterDeath,
  changeCase "postdeath-reserve" "Der Vorbehalt ist für die Änderung nach Tod und Geburt belegt." deathBeforeBirth
    { afterDeath with reservedPowerForThisChange := .yes },
  changeCase "postdeath-change-before" "Die Änderung bei t28 liegt vor dem Tod bei t30." deathBeforeBirth { afterDeath with atTime := 28 },
  changeCase "postdeath-birth-before" "Der Dritte wird bereits bei t5 geboren. Der Versprechensempfänger stirbt erst danach." deathLife afterDeath,
  changeCase "postdeath-birth-open" "Es steht eine Geburt bis t50 fest. Ihr Verhältnis zum Todeszeitpunkt t30 bleibt offen."
    { deathLife with birth := .notYetBorn contract.key.beneficiary 50 .no } afterDeath,
  substitutionCase "substitution-power-only" "Vorbehaltene Zustimmungslosigkeit und rechtlicher Zweifelsfall belegen die Befugnis. Die vollständige Akte belegt keine Ausübung."
    { testament with acts := absentRecord },
  substitutionCase "substitution" "Eine zu Lebzeiten errichtete Verfügung von Todes wegen setzt mit dem Tod bei t30 einen Ersatzbegünstigten ein."
    testament,
  substitutionCase "substitution-contract" "Eine bezeugte Regelung in einem wirksamen Erbvertrag ersetzt den ursprünglich bezeichneten Dritten."
    { testament with acts := recorded { testamentAct with form := .inheritanceContract } },
  substitutionCase "substitution-with-consent" "Ein Vorbehalt besteht nur mit Zustimmung des Versprechenden. Der besondere gesetzliche Weg nach § 332 wird dadurch nicht getragen."
    { testament with permission := some { testamentPermission with withoutPromisorConsent := .no } },
  substitutionCase "substitution-contrary" "Die Parteien schließen die betreffende Ausübung in einer Verfügung von Todes wegen aus."
    { testament with permission := some { testamentPermission with permittedByTestament := exact false "Ausübungsweg ausdrücklich ausgeschlossen." } },
  acquisitionCase "rejection" "Die zwischen Abgabe t23 und Zugang t35 getrennte Zurückweisung betrifft das bei t10 erworbene Recht. Der Zugang beim Versprechenden ist belegt."
    contract grants immediate rejected,
  acquisitionCase "rejection-addressee" "Der Dritte richtet die Zurückweisung nur an den Versprechensempfänger."
    contract grants immediate wrongAddressee,
  acquisitionCase "rejection-before-acquisition" "Die sonst einschlägige Erklärung erreicht den Versprechenden bei t25 vor dem Erwerb bei t30."
    contract grants onDeath (exactReceipted 25),
  acquisitionCase "rejection-history-open" "Ein Zugang bei t35 ist beobachtet. Ein früherer rechtlich entscheidender Empfang wäre in dieser Akte ergebnisrelevant und ist nicht geprüft."
    contract grants immediate { rejected with rejection := recorded { refusal with access := .fromReceipt { receipt with deliveryHistoryClosed := .unknown } } },
  acquisitionCase "rejection-no-access" "Die abgeschlossene Zugangsakte weist bis zur Bewertung ausdrücklich keinen wirksamen Zugang aus."
    contract grants immediate { rejected with rejection := recorded { refusal with access := .fromReceipt { receipt with deliveries := [] } } },
  acquisitionCase "rejection-prior-substitution" "Der ursprünglich erworbene Anspruch ist bereits bei t30 von einer wirksamen Ersetzung betroffen. Die Zurückweisung dieses alten Rechts erreicht den Versprechenden erst bei t35."
    contract grants { immediate with life := deathLife } { rejected with replacement := testament },
  demo "defense-same-contract" "Die rechtlich beurteilte Einwendung betrifft denselben Vertrag und dieselbe Leistung des Versprechenden gegenüber dem Dritten."
    contract [defenseRule contract grants immediate emptyHistory defense],
  demo "defense-unrelated-contract" "Eine persönliche Einwendung aus einem anderen Vertrag trägt die Einwendung gegen den Dritten nach § 334 nicht."
    contract [defenseRule contract grants immediate emptyHistory { defense with key := { contract.key with contract := "Vertrag H" } }],
  demo "defense-extent-open" "Die Herkunft aus dem Vertrag ist belegt. Die sachliche Reichweite der Einwendung für diese Leistung bleibt offen."
    contract [defenseRule contract grants immediate emptyHistory { defense with extendsToThisPerformance := .unknown }],
  demandCase "demand-both" "Der Versprechensempfänger kann Leistung an den Dritten verlangen, dem zugleich ein eigener Anspruch zusteht." grants,
  demandCase "demand-unequal" "Der Versprechensempfänger kann Leistung an den Dritten verlangen. Die Auslegung nach § 329 trägt kein eigenes Forderungsrecht des Dritten." onlyFulfils,
  demandCase "demand-after-rejection" "Der Dritte hat sein Recht zurückgewiesen. Die Leistung ist ihm nach der rechtlich geprüften Fallannahme weiterhin schuldrechtlich zugedacht."
    grants demand rejected,
  demandCase "demand-to-self" "Der Versprechensempfänger verlangt die Leistung an sich selbst." grants { demand with payee := contract.key.promisee },
  demandCase "demand-other-will" "Besondere Bestimmung schließt die Befugnis des Versprechensempfängers aus."
    grants { demand with reading := exact false "Abweichende Parteiabrede" }]

end Examples

def package : Package :=
  ⟨"third-party-beneficiary", "Vertrag zugunsten Dritter nach §§ 328–335 BGB", Examples.cases⟩

end GermanLegalLean.BGB.ThirdPartyBeneficiary
