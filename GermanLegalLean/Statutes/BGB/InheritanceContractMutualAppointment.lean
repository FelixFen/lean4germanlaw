import GermanLegalLean.Statutes.BGB.InheritanceContractDispositions

namespace GermanLegalLean.BGB.InheritanceContractMutualAppointment

open InheritanceContractDispositions (ReviewedContract Relationship)
open JointTestamentForms (Originator)
open JointTestamentMutualAppointment (Interpretation)
open PerformanceBreach (Occurrence)

abbrev heirSource := "bgb.2280.1.correspondence-for-mutual-heir-appointment-and-shared-estate-to-third-party"
abbrev legacySource := "bgb.2280.1.correspondence-for-mutual-heir-appointment-and-deferred-legacy"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def emit (id subject outcome source : String) (g : Guard) (t : Option Tick := none) : Branch String :=
  ⟨id,[source],subject,outcome,g,if g.established then t else none⟩

structure NamedHeir where
  appointment : InheritanceContractDispositions.Disposition
  beneficiary : String
  assessedAsHeirInThisContract : Evidence := .unknown
  deriving Repr

def NamedHeir.appointsOther (h : NamedHeir) (c : ReviewedContract) (who : Originator) (source : String) : Guard :=
  .all [h.appointment.appearsIn c source,
    (c.party who).personalTestator,(c.party who).eligibleTestator c.document.concluded.atTime,
    .check "Die bezeichnete Erbeinsetzung stammt von der hier geprüften Vertragsseite und benennt die andere"
      (h.appointment.declarant == (c.party who).person && h.beneficiary == (c.party who.other).person),
    match h.appointment.kind with
    | .heirAppointment => .top
    | .unknown => gap source "Die konkrete Anordnung wird als Erbeinsetzung eingeordnet"
    | .disputed => fact source "Einordnung der Anordnung als Erbeinsetzung ist streitig" .disputed
    | _ => .bottom,
    fact source "Die andere Vertragspartei soll durch die bezeichnete Klausel Erbe sein" h.assessedAsHeirInThisContract]

structure MutualHeirship where
  contract : ReviewedContract
  relationship : Relationship
  first : NamedHeir
  second : NamedHeir
  deriving Repr

def MutualHeirship.qualifies (m : MutualHeirship) (source : String) : Guard := .all [
  m.contract.qualifies source,
  (match m.relationship with
   | .spouses proved | .registeredLifePartners proved =>
     fact source "Beide Vertragsparteien waren im Errichtungszeitpunkt miteinander verheiratet oder registrierte Lebenspartner" proved
   | .engaged _ | .other => .bottom
   | .unknown => gap source "Rechtsstellung der beiden Vertragsparteien, die § 2280 voraussetzt"
   | .disputed => fact source "Ehe oder registrierte Lebenspartnerschaft der Vertragsparteien ist streitig" .disputed),
  m.first.appointsOther m.contract .first source,m.second.appointsOther m.contract .second source]

structure DiedInOrder where
  first : Originator
  firstPerson : String
  secondPerson : String
  firstDeath : Occurrence
  secondDeath : Occurrence
  deathsLegallyEstablishedForThisContract : Evidence := .unknown
  deriving Repr

def DiedInOrder.established (d : DiedInOrder) (m : MutualHeirship) (source : String) : Guard :=
  let c := m.contract.document
  .all [
    .check "Beide Todesfälle beziehen sich auf genau diese zwei Parteien"
      (d.firstPerson == (m.contract.party d.first).person && d.secondPerson == (m.contract.party d.first.other).person &&
        !d.firstDeath.name.isEmpty && !d.secondDeath.name.isEmpty),
    d.firstDeath.observed c.asOf "Erster festgestellter Tod eines Vertragsteils" [source],
    d.secondDeath.observed c.asOf "Festgestellter Tod der überlebenden Vertragspartei" [source],
    fact source "Für die konkrete Auslegung sind beide Todesfälle rechtlich festgestellt" d.deathsLegallyEstablishedForThisContract,
    (if c.concluded.established == .yes &&
        ((c.concluded.name == d.firstDeath.name && d.firstDeath.established == .yes) ||
          (c.concluded.name == d.secondDeath.name && d.secondDeath.established == .yes)) then
      fact source "Der positiv belegte Vertragsabschluss und ein davon getrennter Todesfall tragen dieselbe Ereigniskennung" .disputed
    else .top),
    (if d.firstDeath.name == d.secondDeath.name && d.firstDeath.established == .yes &&
        d.secondDeath.established == .yes then
      fact source "Zwei verschiedene Vertragspartner tragen dieselbe Kennung bei ihren positiv festgestellten Todesfällen" .disputed
    else .check "Beide Todesfälle sind je als eigener Vorgang bezeichnet" (d.firstDeath.name != d.secondDeath.name)),
    (if d.firstDeath.atTime == c.concluded.atTime then gap source "Abschluss des Erbvertrags und erster Tod am selben Zeitmarker sind geordnet"
    else if d.firstDeath.atTime < c.concluded.atTime && d.firstDeath.established == .yes &&
        c.concluded.established == .yes && d.deathsLegallyEstablishedForThisContract == .yes then
      fact source "Erster festgestellter Tod liegt vor der als gemeinsam abgeschlossen belegten Errichtung" .disputed
    else .check "Der Erbvertrag ist vor jedem Todesfall errichtet worden" (c.concluded.atTime < d.firstDeath.atTime)),
    if d.firstDeath.atTime == d.secondDeath.atTime then gap source "Reihenfolge der Todesfälle am gemeinsamen Zeitmarker"
    else .check "Die bezeichnete überlebende Person starb nach dem zuerst verstorbenen Vertragsteil"
      (d.firstDeath.atTime < d.secondDeath.atTime)]

structure RemainingEstate where
  contract : String
  provision : String
  thirdParty : String
  afterSurvivorsDeath : Evidence := .unknown
  coversBothEstates : Evidence := .unknown
  bothSidesDeterminedThisProvision : Evidence := .unknown
  deriving Repr

def RemainingEstate.correspondence (d : RemainingEstate) (m : MutualHeirship) : Guard := .all [
  m.qualifies heirSource,
  .check "Beide Vertragsparteien und die bezeichnete Nachlasszuweisung beziehen sich auf genau den Erbvertrag"
    (d.contract == m.contract.document.id && !d.provision.isEmpty && !d.thirdParty.isEmpty &&
      d.thirdParty != m.contract.document.first.person && d.thirdParty != m.contract.document.second.person),
  fact heirSource "Der beiderseitige Nachlass soll der dritten Person zugeordnet werden" d.coversBothEstates,
  fact heirSource "Die Zuweisung soll beim Tod der überlebenden Partei eintreten" d.afterSurvivorsDeath,
  fact heirSource "Die gegenseitigen Erklärungen enthalten genau diese gemeinsam getroffene Zuweisung" d.bothSidesDeterminedThisProvision]

structure LaterLegacy where
  disposition : InheritanceContractDispositions.Disposition
  legatee : String
  legacyForThisSpecificPersonIsEstablished : Evidence := .unknown
  theLegacyIsToBePerformedAfterDeathOfSurvivor : Evidence := .unknown
  deriving Repr

def LaterLegacy.correspondence (l : LaterLegacy) (m : MutualHeirship) : Guard := .all [
  m.qualifies legacySource,l.disposition.appearsIn m.contract legacySource,
  (m.contract.party l.disposition.author).personalTestator,
  .check "Der durch die konkret bezeichnete Vermächtnisanordnung bedachte Vertragsempfänger ist bestimmt"
    !l.legatee.isEmpty,
  (match l.disposition.kind with
   | .legacy => .top
   | .unknown => gap legacySource "Rechtlicher Charakter der konkreten Anordnung als Vermächtnis"
   | .disputed => fact legacySource "Vermächtnischarakter der Anordnung ist streitig" .disputed
   | _ => .bottom),
  fact legacySource "Die konkret bestimmte Person ist mit genau diesem Vermächtnis bedacht"
    l.legacyForThisSpecificPersonIsEstablished,
  fact legacySource "Der Erbvertrag verlangt die Erfüllung des bezeichneten Vermächtnisses nach dem Tod des Überlebenden"
    l.theLegacyIsToBePerformedAfterDeathOfSurvivor]

def RemainingEstate.defaultMeaning (d : RemainingEstate) (m : MutualHeirship) (i : Interpretation) : Guard :=
  .all [d.correspondence m,i.permitsFallback heirSource]

def LaterLegacy.defaultMeaning (l : LaterLegacy) (m : MutualHeirship) (i : Interpretation) : Guard :=
  .all [l.correspondence m,i.permitsFallback legacySource]

def RemainingEstate.findings (d : RemainingEstate) (m : MutualHeirship) (i : Interpretation)
    (timing : Option DiedInOrder := none) : List (Branch String) :=
  let subject := d.contract ++ " · " ++ d.provision ++ " · " ++ d.thirdParty
  let default := d.defaultMeaning m i
  [emit "2280-section-2269-one-applies-to-the-specific-shared-estate-designation" subject
    "Auf die Anordnung zum beiderseitigen Nachlass ist § 2269 Absatz 1 entsprechend anzuwenden."
    heirSource (d.correspondence m),
   emit "2280-the-assessed-default-designates-a-third-party-as-heir-of-the-last-to-die" subject
    "In der bezeichneten Zweifelslage ist der Dritte für den ganzen Nachlass als Erbe des zuletzt Versterbenden eingesetzt."
    heirSource default,
   emit "2280-which-contract-party-died-last-is-verified-for-the-specific-succession" subject
    ("Die gesetzlich ausgelegte Erbeinsetzung betrifft jetzt konkret den Nachlass der zuletzt verstorbenen Person " ++
      (timing.map (·.secondPerson)).getD "mit noch offener Identität" ++ ".")
    heirSource (.all [default,timing.elim (gap heirSource "Reihenfolge beider konkret belegten Todesfälle")
      (·.established m heirSource)]) (timing.map (·.secondDeath.atTime))]

def LaterLegacy.findings (l : LaterLegacy) (m : MutualHeirship) (i : Interpretation)
    (timing : Option DiedInOrder := none) : List (Branch String) :=
  let subject := l.disposition.contract ++ " · " ++ l.disposition.clause ++ " · " ++ l.legatee
  let default := l.defaultMeaning m i
  [emit "2280-section-2269-two-applies-to-the-specific-legacy-in-the-contract" subject
    "Auf das nach dem Tod der überlebenden Vertragspartei zu erfüllende Vermächtnis ist § 2269 Absatz 2 entsprechend anzuwenden."
    legacySource (l.correspondence m),
   emit "2280-the-assessed-default-defers-the-legacy-accrual-until-the-survivor-dies" subject
    "Im ausgewerteten Zweifel bezeichnet die Anordnung den Tod der überlebenden Person als vorgesehenen Anfallszeitpunkt."
    legacySource default,
   emit "2280-the-last-death-date-for-legacy-accrual-is-verified" subject
    "Der belegte Tod der zuletzt verstorbenen Person bestimmt den in der Auslegung vorgesehenen Stichtag. Der tatsächliche Erwerb hängt von den übrigen Wirksamkeitsvoraussetzungen ab."
    legacySource (.all [default,timing.elim (gap legacySource "Konkreter Tod der überlebenden Vertragspartei als ausgelegter Stichtag")
      (·.established m legacySource)]) (timing.map (·.secondDeath.atTime))]

namespace Examples

open InheritanceContractFormation (Contract Party)

private def testator (person : String) : Party :=
  let assessed : PersonFacts := ⟨some 45,.no,.no,.no,.no,.no⟩
  ⟨person,.testator,.personally person .yes,.yes,⟨person,200,assessed,.yes⟩,.yes,none⟩
private def c : Contract := ⟨"Erbvertrag G77","Sache N81",testator "Ursula Bahr",testator "Regine Bahr",
  ⟨"Gemeinsame Vertragserrichtung S3",200,.yes⟩,920,.yes,.yes⟩
private def agreement : ReviewedContract := .legallyAssessed c .yes
private def appointment (who : Originator) : NamedHeir :=
  let a := (agreement.party who).person
  let b := (agreement.party who.other).person
  ⟨⟨c.id,"Einsetzung von " ++ b,who,a,.heirAppointment,.contractual .yes,.yes⟩,b,.yes⟩
private def arrangement : MutualHeirship := ⟨agreement,.spouses .yes,appointment .first,appointment .second⟩
private def retired : RemainingEstate := ⟨c.id,"Schlusseinsetzung E81","Amira Pohl",.yes,.yes,.yes⟩
private def deposit : LaterLegacy := ⟨⟨c.id,"Vermächtnis K13",.first,c.first.person,.legacy,.contractual .yes,.yes⟩,
  "Bibliothek des Ortes",.yes,.yes⟩
private def actual : DiedInOrder := ⟨.first,c.first.person,c.second.person,
  ⟨"Erster Erbfall B6",500,.yes⟩,⟨"Zweiter Erbfall B7",720,.yes⟩,.yes⟩
private def aliasedDeath : DiedInOrder := {actual with firstDeath.name := c.concluded.name}
private def ordinaryLegacy : InheritanceContractDispositions.CorrespondingReview :=
  ⟨agreement,deposit.disposition,.legateePredeceases,.yes⟩
private def predeceased : InheritanceContractDispositions.Predecease :=
  ⟨c.id,deposit.disposition.clause,deposit.legatee,.yes,⟨"Vorversterben der Bedachten",430,.yes⟩,
    deposit.disposition.declarant,actual.firstDeath⟩
private def doubt : Interpretation := .doubtAfterReview .yes
private def opened (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 19000
set_option maxHeartbeats 42500000

theorem both_directly_listed_relationships_and_corresponding_alternatives_are_checked :
    (retired.correspondence arrangement).established &&
    (deposit.correspondence arrangement).established &&
    (deposit.correspondence {arrangement with relationship := .registeredLifePartners .yes}).established &&
    (deposit.correspondence {arrangement with relationship := .engaged .yes}).established false &&
    (deposit.correspondence {arrangement with second.beneficiary := "Andere Person"}).established false &&
    ({retired with coversBothEstates := .no}.correspondence arrangement).established false := by decide

theorem the_default_meaning_can_be_determined_separately_from_identifying_the_decedent_and_legacy_date :
    (retired.defaultMeaning arrangement doubt).established && (deposit.defaultMeaning arrangement doubt).established &&
    (deposit.defaultMeaning arrangement (.settledAfterReview .yes)).established false &&
    ({deposit with theLegacyIsToBePerformedAfterDeathOfSurvivor := .no}.defaultMeaning arrangement doubt).established false &&
    (actual.established arrangement heirSource).established &&
    opened ({actual with firstDeath.atTime := c.concluded.atTime}.established arrangement legacySource) &&
    opened ({actual with secondDeath.atTime := actual.firstDeath.atTime}.established arrangement heirSource) &&
    ((aliasedDeath.established arrangement legacySource).gaps.any (·.evidence == .disputed)) := by decide

theorem the_legacy_interpretation_can_designate_a_date_even_if_the_legatee_predeceased :
    (predeceased.invalidates ordinaryLegacy).established &&
    (deposit.findings arrangement doubt (some actual)).any (fun f =>
      f.id == "2280-the-last-death-date-for-legacy-accrual-is-verified" && f.guard.established &&
      f.eventAt == some actual.secondDeath.atTime) := by decide

private def row (id description : String) (results : List (Branch String)) : PackageCase :=
  ⟨"ICM-" ++ id,description,results,some c.asOf,[],
    ["Die gesetzliche Auslegungsregel bezieht sich auf den bezeichneten Erbvertrag. Die tatsächliche Erb- oder Vermächtnisberechtigung erfordert weitere Voraussetzungen."]⟩

def cases : List PackageCase := [
  row "SHARED-ESTATE" "Der beiderseitige Nachlass soll nach dem Tod der überlebenden Ehegattin einer anderen Person zufallen. Beide Todesfälle sind zeitlich belegt."
    (retired.findings arrangement doubt (some actual)),
  row "ONLY-ONE-ESTATE" "Die Zuweisung betrifft ausdrücklich einen statt beider Nachlässe."
    ({retired with coversBothEstates := .no}.findings arrangement doubt),
  row "LEGACY-AS-ALTERNATIVE" "Dieselbe Art von Erbvertrag enthält eine Regel zum später zu erfüllenden Vermächtnis als eigene Anwendungsvoraussetzung."
    (deposit.findings arrangement doubt (some actual)),
  row "INTERPRETED-REFERENCE-DATE-DESPITE-PREDECEASE" "Der Vertrag bezeichnet den Tod der Überlebenden als vorgesehenen Stichtag. Das Vermächtnis bleibt im Fall wegen vorverstorbenen Bedachten unwirksam."
    (deposit.findings arrangement doubt (some actual) ++ [predeceased.finding ordinaryLegacy]),
  row "DEATH-AND-CONTRACT-SHARE-IDENTITY" "Der Vertragsschluss und der erste Todesfall tragen trotz unterschiedlicher Zeitpunkte dieselbe Ereigniskennung."
    (deposit.findings arrangement doubt (some aliasedDeath)),
  row "REGISTERED-PARTNERS" "Registrierte Lebenspartner setzen sich gegenseitig zu Erben ein und ordnen ein nach dem Tod des Überlebenden zu erfüllendes Vermächtnis an."
    (deposit.findings {arrangement with relationship := .registeredLifePartners .yes} doubt (some actual)),
  row "ENGAGED-OUTSIDE" "Zwei Verlobte haben im ausdrücklich geprüften Vertrag eine entsprechende Klausel aufgenommen."
    (deposit.findings {arrangement with relationship := .engaged .yes} doubt (some actual)),
  row "NO-MUTUAL-HEIR-APPOINTMENT" "Eine Vertragspartei hat ausdrücklich eine andere als die zweite Vertragspartei zur Erbin eingesetzt."
    (retired.findings {arrangement with first.beneficiary := "Andere Person"} doubt),
  row "MEANING-CLEAR" "Der zeitliche Gehalt des Vermächtnisses ergibt sich abweichend von der Zweifelsregel unmittelbar aus der geprüften Anordnung."
    (deposit.findings arrangement (.settledAfterReview .yes)),
  row "ACTUAL-DEATH-ORDER-OPEN" "Die Auslegung zur Erbeinsetzung ist belegt. Die tatsächliche Todesreihenfolge bei gleichzeitig erfassten Zeitmarken bleibt offen."
    (retired.findings arrangement doubt (some {actual with secondDeath.atTime := actual.firstDeath.atTime}))]

end Examples

def package : Package := ⟨"inheritance-contract-mutual-appointment",
  "Gegenseitige Erbeinsetzung und vorgesehener späterer Vermächtnisanfall nach § 2280 BGB",Examples.cases⟩

end GermanLegalLean.BGB.InheritanceContractMutualAppointment
