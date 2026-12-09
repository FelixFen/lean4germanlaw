import GermanLegalLean.Statutes.BGB.EstateInterimAdministration

namespace GermanLegalLean.BGB.EstateLiabilities

open InheritanceAcceptance (Observed)
open EstateInterimAdministration (Estate)

private def liabilityId := "bgb.1967.1.1.heir-liability"
private def debtsId := "bgb.1967.2.1.classes-of-estate-liabilities"
private def burialId := "bgb.1968.1.funeral-costs"
private def supportId := "bgb.1969.1.1.thirty-day-support-and-use"
private def testamentId := "bgb.1969.1.2.testamentary-variation"
private def legacyAnalogyId := "bgb.1969.2.1.legacy-rules-by-analogy"
private def summonsId := "bgb.1970.1.creditor-public-summons"
private def pledgedId := "bgb.1971.1.proceeds-of-secured-property"
private def objectId := "bgb.1971.2.reservation-or-separation-object"
private def protectedDebtId := "bgb.1972.1.compulsory-share-legacy-charge"
private def denialId := "bgb.1973.1.1.exhaustion-limited-refusal"
private def priorityId := "bgb.1973.1.2.priority-over-protected-claims"
private def remainderId := "bgb.1973.2.1.surplus-for-enforcement"
private def replacementId := "bgb.1973.2.2.payment-in-lieu-of-surrender"
private def judgmentId := "bgb.1973.2.3.judgment-as-satisfaction"
private def lateId := "bgb.1974.1.1.late-creditor-equivalence"
private def missingPersonId := "bgb.1974.1.2.final-death-determination"
private def rankId := "bgb.1974.2.1.insolvency-rank-among-protected-claims"
private def lateSecuredId := "bgb.1974.3.1.object-based-exception"
private def limitationId := "bgb.1975.1.estate-only-liability"
private def unrestrictedLiabilityId := "bgb.2013.1.1.external-unrestricted-bar"
private def savedRestrictionId := "bgb.2013.1.2.external-preservation-of-restriction"
private def individualLiabilityId := "bgb.2013.2.1.external-individual-restriction"
private def divisionScopeId := "bgb.2060.1.1.external-reservation-after-division"

private def branch (id subject outcome : String) (sources : List String) (guard : Guard)
    (time : Option Tick := none) : Branch String := ⟨id, sources, subject, outcome, guard, time⟩

private def packageCase (c : Estate) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  let premises := (findings.flatMap (·.guard.premises)).eraseDups
  let issues := issues ++ if premises.any (·.evidence == .disputed) then
    ["Mindestens eine Fallprämisse ist widersprüchlich belegt."] else []
  ⟨c.id, c.description, findings, some c.asOf, premises, issues⟩

inductive HeirBurden where
  | mandatoryShare | legacy | testamentaryCharge | funeral | thirtyDaySupport | another
  deriving BEq, Repr

def HeirBurden.protectedBy1972 : HeirBurden → Bool
  | .mandatoryShare | .legacy | .testamentaryCharge => true
  | _ => false

inductive Origin where
  | decedent
  | heirAsSuch (burden : HeirBurden)
  | personalOfHeir
  | unsettled
  deriving BEq, Repr

def Origin.isEstateLiability (source : Origin) : Guard := match source with
  | .decedent => .check "Rechtsgeprüfte Einordnung als vom Erblasser herrührende Schuld" true
  | .heirAsSuch _ => .check "Rechtsgeprüfte Einordnung als Verbindlichkeit des Erben als solchen" true
  | .personalOfHeir => .check "Festgestellte Eigenverbindlichkeit des Erben ohne Nachlassbezug" false
  | .unsettled => .fact "Verbindlichkeit ist eine Nachlassverbindlichkeit" .unknown [debtsId]

def Origin.protectedDebt (source : Origin) : Guard := match source with
  | .heirAsSuch burden => .check "Verbindlichkeit aus Pflichtteilsrecht, Vermächtnis oder Auflage"
      burden.protectedBy1972
  | .unsettled => .fact "Einordnung als Pflichtteilsrecht, Vermächtnis oder Auflage" .unknown [protectedDebtId]
  | _ => .bottom

structure Party where
  heir : String
  calledAsHeir : Evidence := .unknown
  deriving Repr

def Party.qualified (p : Party) (c : Estate) (refs : List String) : Guard := .all [
  .check "Der geprüfte Erbe ist bezeichnet und vom Erblasser verschieden" (!p.heir.isEmpty && p.heir != c.decedent),
  .fact "Die bezeichnete Person ist in der geprüften Rolle Erbe des Nachlasses" p.calledAsHeir refs]

structure Debt where
  id : String
  estate : String
  obligor : String
  claimant : String
  origin : Origin
  established : Evidence := .unknown
  deriving Repr

def Debt.inEstate (debt : Debt) (c : Estate) (p : Party) : Guard := .all [
  .check "Verbindlichkeit, Nachlass und in Anspruch genommener Erbe stimmen überein"
    (!debt.id.isEmpty && debt.estate == c.estate && debt.obligor == p.heir),
  .fact "Bestand der bezeichneten Verbindlichkeit im geprüften Zeitraum festgestellt" debt.established [liabilityId, debtsId],
  debt.origin.isEstateLiability]

inductive AssetUse where
  | satisfaction | preservedRight
  deriving BEq, Repr

inductive Reach where
  | general
  | concerning (asset : String) (purpose : AssetUse)
  deriving BEq, Repr

/-- Ein einzelner Anspruchsausschnitt. Mehrere Gegenstände und der ungesicherte
    Rest einer Forderung erhalten getrennte Ausschnittkennungen. -/
structure Claim where
  debt : Debt
  extent : String
  reach : Reach
  claimantEntitled : Evidence := .unknown
  deriving Repr

def Claim.subject (f : Claim) : String := s!"{f.debt.id} ({f.extent})"

def Claim.qualified (f : Claim) (c : Estate) (p : Party) (refs : List String) : Guard := .all [
  f.debt.inEstate c p, .check "Berechtigter und Anspruchsausschnitt sind bezeichnet"
    (!f.debt.claimant.isEmpty && !f.extent.isEmpty),
  .fact "Die Person ist zur Geltendmachung des bezeichneten Anspruchsausschnitts berechtigt"
    f.claimantEntitled refs]

namespace Basic

structure Facts where
  context : Estate
  heir : Party
  debt : Debt
  deriving Repr

def Facts.findings (f : Facts) : List (Branch String) :=
  let c := f.context
  let classification := Guard.all [c.contextAt c.asOf, f.debt.inEstate c f.heir]
  let category := match f.debt.origin with
    | .decedent => "Vom Erblasser herrührende Schuld"
    | .heirAsSuch _ => "Den Erben als solchen treffende Verbindlichkeit"
    | _ => "Nachlassverbindlichkeit"
  [branch "estate-liability-classified" f.debt.id s!"{category} gehört zu den Nachlassverbindlichkeiten."
    [debtsId] classification,
   branch "heir-liable-for-estate-debt" f.debt.id
    "Der bezeichnete Erbe haftet dem Grunde nach für diese Nachlassverbindlichkeit."
    [liabilityId, debtsId] (.all [classification, f.heir.qualified c [liabilityId]])]

def Facts.toPackageCase (f : Facts) : PackageCase := packageCase f.context f.findings
  ["Haftungsumfang, Rang, Geltendmachung, Erfüllung und Vollstreckung sind gesonderte Rechtsfragen."]

structure Funeral where
  context : Estate
  heir : Party
  expense : String
  burialOfDecedent : Evidence := .unknown
  qualifiesAsBurialCost : Evidence := .unknown
  expenseOccurred : Observed := {}
  deriving Repr

def Funeral.costs (f : Funeral) : Guard := .all [f.context.contextAt f.context.asOf,
  f.heir.qualified f.context [burialId], .check "Konkrete Kostenposition bezeichnet" (!f.expense.isEmpty),
  .fact "Beerdigung betrifft gerade den Erblasser dieses Nachlasses" f.burialOfDecedent [burialId],
  .fact "Die Position ist nach ihrer Art und ihrem Umfang rechtlich als Begräbniskosten festgestellt"
    f.qualifiesAsBurialCost [burialId],
  f.context.observe f.expenseOccurred "Diese Kostenposition entstand" f.context.asOf [burialId]]

def Funeral.findings (f : Funeral) : List (Branch String) :=
  [branch "heir-bears-funeral-expense" f.expense
    "Die Kostenposition der Beerdigung des Erblassers trägt der bezeichnete Erbe."
    [burialId] f.costs f.expenseOccurred.time]

def Funeral.toPackageCase (f : Funeral) : PackageCase := packageCase f.context f.findings
  ["Geprüft wird die Kostentragung. Ein Zahlungs- oder Erstattungsanspruch einer bestimmten Person und der Erstattungsweg benötigen eigene Belege."]

end Basic

namespace ThirtyDays

/-- Beleg für die ersten 30 Tage nach einem konkreten Erbfall. Beide
    Kalendergrenzen kommen aus der Rechtsprüfung des Sachverhalts. -/
structure Window where
  anchoredToDeath : Option Tick := none
  firstIncluded : Option Tick := none
  firstExcluded : Option Tick := none
  certified : Evidence := .unknown
  deriving Repr

def Window.contains (w : Window) (c : Estate) (t : Tick) : Guard :=
  match w.firstIncluded, w.firstExcluded with
  | some start, some finish =>
    if w.certified == .yes && w.anchoredToDeath == some c.fallAt && c.fallAt ≤ start && start < finish then
      .check s!"Bezugszeit t={t} liegt in der rechtsgeprüften Zeitspanne von t={start} bis vor t={finish}"
        (start ≤ t && t < finish)
    else .fact "Rechtsgeprüfte Berechnung der ersten 30 Tage für diesen Erbfall"
      (if w.certified == .disputed then .disputed else .unknown) [supportId]
  | _, _ => .fact "Rechtsgeprüfte Berechnung der ersten 30 Tage für diesen Erbfall"
      (if w.certified == .disputed then .disputed else .unknown) [supportId]

inductive Item where
  | provision (name : String)
  | dwelling (name : String)
  | householdObject (name : String)
  deriving Repr

def Item.subject : Item → String
  | .provision name => s!"Unterhalt {name}"
  | .dwelling name => s!"Wohnung {name}"
  | .householdObject name => s!"Haushaltsgegenstand {name}"

def Item.name : Item → String
  | .provision name | .dwelling name | .householdObject name => name

def Item.obligation : Item → String
  | .provision name => s!"Unterhalt {name} im nach dem bisherigen Unterhalt rechtlich bestimmten Umfang gewähren"
  | .dwelling name => s!"Benutzung der Wohnung {name} im erfassten Umfang gestatten"
  | .householdObject name => s!"Benutzung des Haushaltsgegenstands {name} im erfassten Umfang gestatten"

structure Facts where
  context : Estate
  heir : Party
  relative : String
  item : Item
  toBeProvidedAt : Tick
  familyMember : Evidence := .unknown
  inHouseholdAtDeath : Evidence := .unknown
  receivedMaintenanceAtDeath : Evidence := .unknown
  itemAndExtentPreviouslyCovered : Evidence := .unknown
  window : Window := {}
  testamentChangesThisItem : Evidence := .unknown
  deriving Repr

def Facts.ordinary (f : Facts) : Guard := .all [f.context.contextAt f.toBeProvidedAt,
  f.heir.qualified f.context [supportId],
  .check "Familienangehöriger und beantragte Unterhalts- oder Nutzungsleistung sind bezeichnet"
    (!f.relative.isEmpty && !f.item.name.isEmpty),
  .fact "Person ist Familienangehöriger des Erblassers" f.familyMember [supportId],
  .fact "Person gehörte beim Tod dem Hausstand des Erblassers an" f.inHouseholdAtDeath [supportId],
  .fact "Person bezog zur Zeit des Todes Unterhalt vom Erblasser" f.receivedMaintenanceAtDeath [supportId],
  .fact "Beantragte Leistung ist im konkreten Umfang des bisherigen Unterhalts und der bisherigen Nutzung erfasst"
    f.itemAndExtentPreviouslyCovered [supportId],
  f.window.contains f.context f.toBeProvidedAt]

def Facts.findings (f : Facts) : List (Branch String) :=
  let change := Guard.fact "Eine wirksame letztwillige Verfügung ändert die gesetzliche Regel gerade für diese Leistung"
    f.testamentChangesThisItem [testamentId]
  let ordinary := Guard.all [f.ordinary, .deny change]
  let subject := s!"{f.item.subject} für {f.relative}"
  [branch "thirty-days-statutory-obligation" subject s!"Der Erbe muss {f.item.obligation}."
    [supportId, testamentId] ordinary (some f.toBeProvidedAt),
   branch "thirty-days-testamentary-variation" subject
    "Für die gesetzlich erfasste Leistung ist die abweichende letztwillige Anordnung maßgeblich."
    [testamentId, supportId] (.all [f.ordinary, change]) (some f.toBeProvidedAt),
   branch "thirty-days-legacy-rules-by-analogy" subject
    "Auf diesen gesetzlichen Dreißigsten sind die Vorschriften über Vermächtnisse entsprechend anzuwenden."
    [legacyAnalogyId, supportId] ordinary (some f.toBeProvidedAt)]

def Facts.toPackageCase (f : Facts) : PackageCase := packageCase f.context f.findings
  ["Wirksamkeit und genauer Inhalt einer letztwilligen Abweichung sind gesondert geprüft. Einzelne entsprechende Vermächtnisfolgen bleiben dem jeweiligen Anwendungsfall zugeordnet."]

end ThirtyDays

namespace Summons

structure Proceeding where
  id : String
  estate : String
  announced : Observed := {}
  properCreditorSummons : Evidence := .unknown
  deriving Repr

def Proceeding.actual (p : Proceeding) (c : Estate) (t : Tick) : Guard := .all [c.contextAt t,
  .check "Aufgebotsverfahren ist diesem Nachlass eindeutig zugeordnet" (!p.id.isEmpty && p.estate == c.estate),
  c.observe p.announced "Gerichtliche Aufforderung an Nachlassgläubiger zur Forderungsanmeldung ergangen" t [summonsId],
  .fact "Gerichtszuständigkeit und Wirksamkeit des Aufgebots für Nachlassgläubiger sind geprüft"
    p.properCreditorSummons [summonsId]]

inductive InterestKind where
  | pledge | equivalentToPledge | immovableExecution
  | priorityNotice | separationInInsolvency
  deriving BEq, Repr

def InterestKind.satisfaction : InterestKind → Bool
  | .pledge | .equivalentToPledge | .immovableExecution => true
  | _ => false

def InterestKind.label : InterestKind → String
  | .pledge => "Pfandrecht"
  | .equivalentToPledge => "dem Pfandrecht im Insolvenzverfahren gleichgestelltes Recht"
  | .immovableExecution => "Befriedigungsrecht bei Immobiliarzwangsvollstreckung"
  | .priorityNotice => "Vormerkung"
  | .separationInInsolvency => "Aussonderungsrecht im Insolvenzverfahren"

structure Interest where
  claim : String
  claimant : String
  asset : String
  kind : InterestKind
  established : Evidence := .unknown
  deriving Repr

def Interest.protects (interest : Interest) (f : Claim) : Guard := match f.reach with
  | .general => .bottom
  | .concerning target purpose => .all [
    .check "Nachweis betrifft gerade die Forderung, den Anspruchsinhaber und den bezeichneten Gegenstand"
      (!target.isEmpty && interest.asset == target && interest.claim == f.debt.id && interest.claimant == f.debt.claimant),
    .check "Gegenstandsbezogene Reichweite entspricht der gesetzlichen Gläubigergruppe"
      (if interest.kind.satisfaction then purpose == .satisfaction else purpose == .preservedRight),
    .fact s!"Bestehendes {interest.kind.label} am bezeichneten Gegenstand rechtlich festgestellt"
      interest.established [if interest.kind.satisfaction then pledgedId else objectId]]

structure InterestRecord where
  interests : List Interest := []
  completeForExtent : Evidence := .unknown
  deriving Repr

def InterestRecord.withKind (record : InterestRecord) (satisfaction : Bool) (f : Claim) : Guard :=
  match f.reach with
  | .general => .bottom
  | .concerning _ purpose =>
    if satisfaction != (purpose == .satisfaction) then .bottom else
    let possible := if record.completeForExtent == .yes then Guard.bottom
      else Guard.fact "Weitere einschlägige Sicherung für diesen Gegenstand ist nach Aktenstand offen"
        (if record.completeForExtent == .disputed then .disputed else .unknown)
        [if satisfaction then pledgedId else objectId]
    .any (possible :: (record.interests.filter (·.kind.satisfaction == satisfaction)).map (·.protects f))

def InterestRecord.exempt (record : InterestRecord) (f : Claim) : Guard :=
  .any [record.withKind true f, record.withKind false f]

structure DivisionReservation where
  coheir : String
  estate : String
  divided : Observed := {}
  relevantExclusionUnder2060 : Evidence := .unknown
  deriving Repr

def DivisionReservation.concerns (d : DivisionReservation) (c : Estate) (p : Party) : Guard := .all [
  .check "Erbauseinandersetzung betrifft diesen Nachlass und diesen Miterben"
    (d.estate == c.estate && d.coheir == p.heir),
  c.observe d.divided "Nachlass unter den Miterben geteilt" c.asOf [protectedDebtId, divisionScopeId],
  .fact "Ausschluss für die anteilige Miterbenhaftung nach § 2060 Nr. 1 für diese Forderung gesondert geprüft"
    d.relevantExclusionUnder2060 [protectedDebtId, divisionScopeId]]

structure Facts where
  context : Estate
  heir : Party
  claim : Claim
  proceeding : Proceeding
  interests : InterestRecord := {}
  division : Option DivisionReservation := none
  deriving Repr

def Facts.common (f : Facts) (refs : List String) : Guard := .all [f.context.contextAt f.context.asOf,
  f.heir.qualified f.context refs, f.claim.qualified f.context f.heir refs]

def Facts.findings (f : Facts) : List (Branch String) :=
  let c := f.context
  let subject := f.claim.subject
  let actual := f.proceeding.actual c c.asOf
  let current refs := Guard.all [f.common refs, actual]
  let privileged := f.claim.debt.origin.protectedDebt
  [branch "creditors-may-be-called" c.estate
    "Nachlassgläubiger können im Aufgebotsverfahren zur Anmeldung ihrer Forderungen aufgefordert werden."
    [summonsId] (c.contextAt c.asOf),
   branch "creditor-summons-observed" f.proceeding.id
    "Die Aufforderung zur Forderungsanmeldung ist für dieses Nachlassgläubigeraufgebot belegt."
    [summonsId] actual f.proceeding.announced.time,
   branch "secured-satisfaction-unaffected" subject
    "Das Aufgebot berührt die Befriedigung aus dem für diesen Anspruch haftenden Gegenstand nicht."
    [pledgedId] (.all [current [pledgedId], f.interests.withKind true f.claim]),
   branch "secured-object-right-unaffected" subject
    "In Ansehung des Gegenstands der Vormerkung oder des Aussonderungsrechts greift das Aufgebot nicht ein."
    [objectId] (.all [current [objectId], f.interests.withKind false f.claim]),
   branch "protected-estate-liability-unaffected" subject
    "Das Aufgebot berührt dieses Pflichtteilsrecht, Vermächtnis oder diese Auflage vorbehaltlich § 2060 Nr. 1 nicht."
    [protectedDebtId] (.all [current [protectedDebtId], privileged])] ++
  f.division.elim [] (fun d => [branch "coheir-division-reservation" subject
    "Für diesen Ausschluss und die geteilte Erbschaft ist der Vorbehalt der anteiligen Miterbenhaftung nach § 2060 Nr. 1 einschlägig."
    [protectedDebtId, divisionScopeId] (.all [current [protectedDebtId], privileged, d.concerns c f.heir]) d.divided.time])

def Facts.toPackageCase (f : Facts) : PackageCase := packageCase f.context f.findings
  ["Gerichtliches Aufgebot, wirksamer Ausschluss, Anmeldung und die Auswirkung auf einen bestimmten Gläubiger sind eigenständige Befunde.",
   "Der Vorbehalt des § 2060 Nr. 1 betrifft die anteilige Miterbenhaftung nach Teilung. Die vollständige Quotenermittlung bleibt gesondert."]

end Summons
/-- Die Kollisionslage nach § 2013 wird jeweils für die konkrete Haftung geprüft.
    Die Bestandsschutzbefunde betreffen die zurückliegende, bereits eingetretene
    Beschränkung desselben Anspruchs und setzen den dort genannten späteren Grund voraus. -/
structure AccessToRestriction where
  generallyUnrestricted : Evidence := .unknown
  individuallyBarred : Evidence := .unknown
  preserved1973 : Evidence := .unknown
  preserved1974 : Evidence := .unknown
  deriving Repr

def AccessToRestriction.general (f : AccessToRestriction) (refs : List String) : Guard :=
  .all [
    .deny (.fact "Maßgebliche allgemeine unbeschränkte Haftung im Sinne des § 2013 Abs. 1 festgestellt"
      f.generallyUnrestricted (unrestrictedLiabilityId :: refs)),
    .deny (.fact "Gerade dieser Gläubiger kann sich auf eine individuell entgegenstehende Haftung berufen"
      f.individuallyBarred (individualLiabilityId :: refs))]

def AccessToRestriction.byExclusion (f : AccessToRestriction) : Guard := .any [f.general [denialId],
  .fact "Bereits eingetretene Beschränkung für diesen Anspruch nach § 1973 nach § 2013 Abs. 1 Satz 2 erhalten"
    f.preserved1973 [denialId, savedRestrictionId]]

def AccessToRestriction.byLateness (f : AccessToRestriction) : Guard := .any [f.general [lateId],
  .fact "Bereits eingetretene Beschränkung für diesen Anspruch nach § 1974 nach § 2013 Abs. 1 Satz 2 erhalten"
    f.preserved1974 [lateId, savedRestrictionId]]

structure Assertion where
  claimant : String
  claim : String
  heir : String
  extent : String
  made : Observed := {}
  verifiedFirstEffective : Evidence := .unknown
  deriving Repr

def Assertion.qualified (a : Assertion) (f : Claim) (c : Estate) (p : Party) (t : Tick) : Guard := .all [
  .check "Geltendmachung durch den bezeichneten Gläubiger für genau diesen Anspruchsausschnitt gegenüber diesem Erben"
    (a.claimant == f.debt.claimant && a.claim == f.debt.id && a.extent == f.extent && a.heir == p.heir),
  c.observe a.made "Geltendmachung gerade gegenüber dem Erben belegt" t [lateId, priorityId],
  .fact "Die bekannte Geltendmachung ist die erste rechtlich maßgebliche Geltendmachung"
    a.verifiedFirstEffective [lateId, priorityId]]

namespace Late

structure DeathOrder where
  estate : String
  person : String
  proceeding : String
  decisionFinal : Observed := {}
  verifiedUnderVerschG : Evidence := .unknown
  deriving Repr

def DeathOrder.valid (d : DeathOrder) (c : Estate) (t : Tick) : Guard := .all [
  .check "Verschollenheitsbeschluss betrifft den Erblasser dieses Nachlasses"
    (!d.proceeding.isEmpty && d.estate == c.estate && d.person == c.decedent),
  .fact "Todeserklärung oder Feststellung der Todeszeit erfolgte nach Verschollenheitsrecht"
    d.verifiedUnderVerschG [missingPersonId],
  c.observe d.decisionFinal "Maßgeblicher Beschluss im Verschollenheitsverfahren rechtskräftig" t [missingPersonId]]

inductive Anchor where
  | ordinaryDeath (verified : Evidence)
  | declarationOfDeath (order : DeathOrder)
  | determinationOfTimeOfDeath (order : DeathOrder)
  | unknown
  deriving Repr

def Anchor.order : Anchor → Option DeathOrder
  | .declarationOfDeath order | .determinationOfTimeOfDeath order => some order
  | _ => none

def Anchor.start (a : Anchor) (c : Estate) (t : Tick) : Guard × Option Tick := match a with
  | .ordinaryDeath known => (.fact "Der Erbfall ist ohne den abweichenden Fristbeginn wegen Verschollenheit rechtlich festgestellt"
      known [lateId, missingPersonId], some c.fallAt)
  | .unknown => (.fact "Maßgeblicher Beginn der Fünfjahreszeit ist geklärt" .unknown [lateId, missingPersonId], none)
  | .declarationOfDeath order | .determinationOfTimeOfDeath order =>
    (order.valid c t, order.decisionFinal.time.map (max c.fallAt))

/-- `expires` bezeichnet den Zeitpunkt des rechtlichen Ablaufs. § 1974
    unterscheidet „später als“ bei Geltendmachung und „vor Ablauf“ bei Kenntnis. -/
structure Clock where
  anchoredTo : Option Tick := none
  expires : Option Tick := none
  legallyFiveYears : Evidence := .unknown
  deriving Repr

def Clock.boundary (clock : Clock) (start : Tick) : Option Tick :=
  match clock.expires with
  | some t => if clock.legallyFiveYears == .yes && clock.anchoredTo == some start && start < t then some t else none
  | none => none

def Clock.verified (clock : Clock) (start : Tick) : Guard :=
  if let some t := clock.boundary start then
    .fact s!"Rechtlich berechneter Ablauf von fünf Jahren für den Anlass bei t={start} ist t={t}" .yes [lateId]
  else .fact s!"Rechtlich berechnete Fünfjahresgrenze passend zum Anlass bei t={start}"
    (if clock.legallyFiveYears == .disputed then .disputed else .unknown) [lateId, missingPersonId]

inductive Knowledge where
  | first (t : Tick) (confirmed : Evidence)
  | noneThrough (t : Tick) (confirmed : Evidence)
  | unknown
  | disputed
  deriving Repr

def Knowledge.before (k : Knowledge) (c : Estate) (limit : Tick) : Guard :=
  let unresolved := Guard.fact "Kenntnisstand dieses Erben vor Ablauf der Fünfjahreszeit belegt" .unknown [lateId]
  let disputed := Guard.fact "Kenntnisstand dieses Erben vor Ablauf der Fünfjahreszeit belegt" .disputed [lateId]
  match k with
  | .first t .yes =>
    if c.asOf < t then unresolved
    else .check s!"Erste festgestellte Kenntnis dieses Erben gerade von dieser Forderung bei t={t} liegt vor t={limit}"
      (t < limit)
  | .noneThrough t .yes =>
    if limit ≤ t && limit ≤ c.asOf then .fact "Bis zum Fristablauf kannte der Erbe diese Forderung erwiesenermaßen nicht"
      .no [lateId] else unresolved
  | .first _ .disputed | .noneThrough _ .disputed | .disputed => disputed
  | _ => unresolved

inductive Registration where
  /-- Die erste wirksame Anmeldung nach festgestellter Verfahrensgeschichte. -/
  | registered (proceeding : String) (claim : String) (entry : Observed) (legallyEffective : Evidence)
  | noneThrough (time : Tick) (confirmed : Evidence)
  | unknown
  | disputed
  deriving Repr

def Registration.applies (r : Registration) (c : Estate) (p : Summons.Proceeding) (f : Claim) (t : Tick) : Guard :=
  match r with
  | .registered procedure claim entry effective =>
    let verified := Guard.all [p.actual c c.asOf,
      .check "Forderungsanmeldung betrifft das Verfahren und die bezeichnete Forderung"
        (procedure == p.id && claim == f.debt.id),
      c.observe entry "Die erste wirksame Anmeldung dieser Forderung im Aufgebotsverfahren ist belegt"
        c.asOf [lateId],
      .fact "Die Anmeldung ist in der konkreten Rechtsfrage wirksam" effective [lateId]]
    if verified.established then .all [verified,
      .check "Erste wirksame Anmeldung liegt bis zur maßgeblichen Zeit vor" (entry.time.any (· ≤ t)),
      .assumed "Die Ausnahme der wirksamen Aufgebotsanmeldung wird unabhängig davon geprüft, wann davor die Fünfjahreszeit abgelaufen ist."
        true [lateId]]
    else .fact "Passende erste Aufgebotsanmeldung oder ihr Fehlen ist für diese Forderung nachzuweisen"
      (if verified.premises.any (·.evidence == .disputed) then .disputed else .unknown) [lateId]
  | .noneThrough coverage confirmed => if t ≤ coverage && confirmed == .yes then
      .fact "Diese Forderung wurde bis zum maßgeblichen Zeitpunkt in keinem einschlägigen Aufgebotsverfahren wirksam angemeldet"
        .no [lateId]
    else .fact "Vollständiger Beleg darüber, ob die Forderung bis zum maßgeblichen Zeitpunkt angemeldet ist"
        (if confirmed == .disputed then .disputed else .unknown) [lateId]
  | .unknown => .fact "Wirksame Anmeldung im Aufgebotsverfahren" .unknown [lateId]
  | .disputed => .fact "Wirksame Anmeldung im Aufgebotsverfahren" .disputed [lateId]

structure Facts where
  summons : Summons.Facts
  assertion : Assertion
  anchor : Anchor := .unknown
  clock : Clock := {}
  knowledge : Knowledge := .unknown
  registration : Registration := .unknown
  access : AccessToRestriction := {}
  deriving Repr

def Facts.endOfFiveYears (f : Facts) (t : Tick) : Option Tick := do
  let (qualified, start) := f.anchor.start f.summons.context t
  if qualified.established then
    let time ← start
    f.clock.boundary time
  else none

def Facts.elapsedForAssertion (f : Facts) (t : Tick) : Guard :=
  let c := f.summons.context
  let (starting, start) := f.anchor.start c t
  .all [starting,
    (match start with
    | some s => f.clock.verified s
    | none => .fact "Zeitpunkt des Fristbeginns bezeichnet" .unknown [lateId, missingPersonId]),
    match f.endOfFiveYears t, f.assertion.made.time with
    | some limit, some asserted => .check s!"Erste Geltendmachung bei t={asserted} liegt später als Fünfjahresgrenze t={limit}"
        (limit < asserted)
    | _, _ => .fact "Zeitvergleich zwischen Geltendmachung und Fünfjahresgrenze möglich" .unknown [lateId]]

def Facts.noKnowledgeBeforeDeadline (f : Facts) (t : Tick) : Guard :=
  match f.endOfFiveYears t with
  | some limit => .deny (f.knowledge.before f.summons.context limit)
  | none => .fact "Kenntnis mit Ablauf der Fünfjahreszeit abgleichbar" .unknown [lateId]

def Facts.equivalentBy (f : Facts) (t : Tick) : Guard :=
  let s := f.summons
  .all [s.common [lateId], s.context.contextAt t,
    f.assertion.qualified s.claim s.context s.heir t,
    f.elapsedForAssertion t, f.noKnowledgeBeforeDeadline t,
    .deny (f.registration.applies s.context s.proceeding s.claim t),
    .deny (s.interests.exempt s.claim), f.access.byLateness]

def Facts.findings (f : Facts) : List (Branch String) :=
  let s := f.summons
  let c := s.context
  let subject := s.claim.subject
  [branch "late-creditor-treated-as-excluded" subject
    "Der Gläubiger steht für die gewählte Forderung einem ausgeschlossenen Nachlassgläubiger gleich."
    [lateId, lateSecuredId] (f.equivalentBy c.asOf) f.assertion.made.time,
   branch "late-creditor-object-right-exempt" subject
    "Auf den durch § 1971 geschützten Gegenstandsbezug findet die Gleichstellung nach § 1974 Abs. 1 keine Anwendung."
    [lateSecuredId, pledgedId, objectId] (.all [s.common [lateSecuredId], s.interests.exempt s.claim])] ++
  f.anchor.order.elim [] (fun order => [branch "five-years-at-earliest-from-final-order" order.proceeding
    "Im geprüften Verschollenheitsfall beginnt die Fünfjahreszeit frühestens mit Rechtskraft des Beschlusses."
    [missingPersonId] (order.valid c c.asOf) order.decisionFinal.time])

end Late

namespace Settlement

structure Exclusion where
  proceeding : String
  claim : String
  extent : String
  excluded : Observed := {}
  legallyEffective : Evidence := .unknown
  deriving Repr

def Exclusion.scope (e : Exclusion) (s : Summons.Facts) (t : Tick) : Guard := .all [
  s.proceeding.actual s.context t,
  .check "Ausschließungsbeschluss betrifft dieses Aufgebot und genau diesen Forderungsausschnitt"
    (e.proceeding == s.proceeding.id && e.claim == s.claim.debt.id && e.extent == s.claim.extent),
  s.context.observe e.excluded "Ausschließungsbeschluss gegen den bezeichneten Gläubiger wirksam ergangen" t [denialId],
  .fact "Verfahrenswirksamkeit und Reichweite des Ausschlusses sind gesondert geprüft" e.legallyEffective [denialId],
  (match s.proceeding.announced.time, e.excluded.time with
   | some announced, some excluded =>
     if announced == excluded then .fact "Reihenfolge von Aufgebot und Ausschluss bei gleicher Zeitmarke" .unknown [denialId]
     else .check s!"Aufforderung zur Anmeldung bei t={announced} ging dem Ausschluss bei t={excluded} voraus"
       (announced < excluded)
   | _, _ => .fact "Aufgebot ging dem Ausschließungsbeschluss zeitlich voraus" .unknown [denialId]),
  .deny (s.interests.exempt s.claim),
  .deny s.claim.debt.origin.protectedDebt]

structure Competitor where
  claim : Debt
  discharged : Observed := {}
  settlementOtherwiseValid : Evidence := .unknown
  higherInInsolvency : Evidence := .unknown
  deriving Repr

def Competitor.qualified (t : Competitor) (s : Summons.Facts) : Guard := .all [
  t.claim.inEstate s.context s.heir,
  .check "Die Vergleichsforderung ist eine andere Verbindlichkeit desselben Nachlasses" (t.claim.id != s.claim.debt.id),
  t.claim.origin.protectedDebt]

def Competitor.notDischargedBefore (other : Competitor) (f : Late.Facts) : Guard :=
  let c := f.summons.context
  match other.discharged.occurred, other.discharged.time, f.assertion.made.time with
  | .no, none, some _ => .fact "Vergleichsforderung blieb bis zur Bewertung unberichtigt" .yes [priorityId]
  | .yes, some paidAt, some assertedAt => .all [
    c.observe other.discharged "Berichtigung dieser konkurrierenden Nachlassverbindlichkeit belegt" c.asOf [priorityId],
    .fact "Berichtigung dieser Verbindlichkeit ist im Übrigen wirksam" other.settlementOtherwiseValid [priorityId],
    if paidAt == assertedAt then .fact "Reihenfolge der Berichtigung und der Geltendmachung bei gleicher Zeitmarke"
      .unknown [priorityId]
    else .check s!"Geltendmachung bei t={assertedAt} erfolgte vor Berichtigung bei t={paidAt}" (assertedAt < paidAt)]
  | .disputed, _, _ => .fact "Vergleichsforderung bei Geltendmachung schon wirksam berichtigt" .disputed [priorityId]
  | _, _, _ => .fact "Zeitliche Reihenfolge von Geltendmachung und Berichtigung belegt" .unknown [priorityId]

def Competitor.rankAllowsPriority (other : Competitor) (f : Claim) : Guard := .any [
  .deny f.debt.origin.protectedDebt,
  .fact "Gläubiger geht der anderen privilegierten Verbindlichkeit im Nachlassinsolvenzverfahren nach ihrer Rangordnung vor"
    other.higherInInsolvency [rankId]]

/-- Geschlossene Salden für genau den geprüften Haftungsumfang in derselben
    Rechnungseinheit. Die Bewertung und die Auswahl der nach dieser Vorschrift
    vorrangigen Nichtausgeschlossenen werden als Rechtsbefunde übernommen. -/
structure Account where
  estateValue : Nat
  towardPreferredNonexcluded : Nat
  claimAmount : Nat
  balancesVerified : Evidence := .unknown
  deriving Repr

def Account.surplus (a : Account) : Nat := a.estateValue - a.towardPreferredNonexcluded

def Account.enforceableFromSurplus (a : Account) : Nat := min a.claimAmount a.surplus

def Account.refusable (a : Account) : Nat := a.claimAmount - a.enforceableFromSurplus

def Account.certifiedComparison (a : Account) (label : String) (condition : Bool) : Guard :=
  if a.balancesVerified == .yes then .all [
    .fact s!"Rechtsgeprüfte vollständige Salden für diesen Ausschnitt: Nachlasswert {a.estateValue}, vorrangige nicht ausgeschlossene Gläubiger {a.towardPreferredNonexcluded}, Forderung {a.claimAmount}"
      .yes [denialId, priorityId, rankId, remainderId],
    .check label condition]
  else .fact "Vollständige rechtsgeprüfte Salden zu diesem Haftungsumfang"
    (if a.balancesVerified == .disputed then .disputed else .unknown) [denialId, remainderId]

theorem Account.surplus_and_refusal_partition_claim (a : Account) :
    a.refusable + a.enforceableFromSurplus = a.claimAmount := by
  exact Nat.sub_add_cancel (Nat.min_le_left _ _)

structure ValuePayment where
  asset : String
  remainsInEstate : Evidence := .unknown
  valueDue : Nat
  trueValueCertified : Evidence := .unknown
  payment : Observed := {}
  paidAmountForAsset : Nat
  paymentOtherwiseEffective : Evidence := .unknown
  deriving Repr

def ValuePayment.qualified (v : ValuePayment) (c : Estate) : Guard := .all [
  .check "Der noch vorhandene, von der Herausgabe betroffene Gegenstand ist genau bezeichnet" (!v.asset.isEmpty),
  .fact "Gegenstand ist noch vorhanden, gehört zum Nachlass und fällt unter die Herausgabepflicht"
    v.remainsInEstate [replacementId],
  .fact "Der für diesen Gegenstand rechtlich maßgebliche Wert ist belegt" v.trueValueCertified [replacementId],
  c.observe v.payment "Eine auf diesen Gegenstand bezogene Wertzahlung ist erfolgt" c.asOf [replacementId],
  .check s!"Die zugeordnete Zahlung {v.paidAmountForAsset} erreicht den rechtlichen Wert {v.valueDue}"
    (v.valueDue ≤ v.paidAmountForAsset),
  .fact "Zahlung ist für diese Abwendung wirksam und dem berechtigten Empfänger zugeordnet"
    v.paymentOtherwiseEffective [replacementId]]

structure Judgment where
  estate : String
  defendant : String
  creditor : String
  claim : String
  extent : String
  otherCreditor : String
  final : Observed := {}
  ordersSatisfaction : Evidence := .unknown
  otherCreditorOfEstate : Evidence := .unknown
  deriving Repr

def Judgment.qualified (j : Judgment) (s : Summons.Facts) : Guard := .all [
  .check "Urteil betrifft den Erben, denselben Nachlass und die bezeichnete Forderung dieses Gläubigers"
    (j.estate == s.context.estate && j.defendant == s.heir.heir && j.creditor == s.claim.debt.claimant &&
      j.claim == s.claim.debt.id && j.extent == s.claim.extent),
  .check "Ein anderer Gläubiger als der im Urteil Bedachte ist bezeichnet"
    (!j.otherCreditor.isEmpty && j.otherCreditor != j.creditor),
  .fact "Die weitere Person ist Gläubiger in diesem Nachlassverhältnis" j.otherCreditorOfEstate [judgmentId],
  s.context.observe j.final "Verurteilung des Erben ist rechtskräftig" s.context.asOf [judgmentId],
  .fact "Urteil verurteilt den Erben zur Befriedigung der bezeichneten Forderung"
    j.ordersSatisfaction [judgmentId]]

structure Facts where
  late : Late.Facts
  exclusion : Option Exclusion := none
  competitor : Option Competitor := none
  account : Option Account := none
  valuePayment : Option ValuePayment := none
  judgment : Option Judgment := none
  deriving Repr

def Facts.excludedBy (f : Facts) (t : Tick) : Guard := .all [f.late.summons.common [denialId],
  match f.exclusion with
  | some exclusion => exclusion.scope f.late.summons t
  | none => .fact "Ausschließungsbeschluss für diesen Forderungsausschnitt im Aufgebotsverfahren nachgewiesen"
      .unknown [denialId]]

def Facts.restrictionByExclusion (f : Facts) (t : Tick) : Guard := .all [
  f.excludedBy t, f.late.access.byExclusion]

def Facts.entitledToRestriction (f : Facts) (t : Tick) : Guard :=
  .any [f.restrictionByExclusion t, f.late.equivalentBy t]

def Facts.priority (f : Facts) (other : Competitor) : List (Branch String) :=
  let s := f.late.summons
  let c := s.context
  let q := s.claim.subject
  let comparable := Guard.all [other.qualified s,
    f.late.assertion.qualified s.claim c s.heir c.asOf, other.notDischargedBefore f.late]
  let literalExclusion := Guard.all [comparable, f.restrictionByExclusion c.asOf]
  let excludedPriorityAt := do
    let asserted ← f.late.assertion.made.time
    let excluded ← f.exclusion.bind (·.excluded.time)
    some (max asserted excluded)
  let equivalent := Guard.all [comparable, f.late.equivalentBy c.asOf, other.rankAllowsPriority s.claim]
  let outcome := "Der Erbe muss die ausgewählte Forderung vor dieser Verbindlichkeit aus Pflichtteilsrecht, Vermächtnis oder Auflage befriedigen."
  [branch "excluded-creditor-has-priority" s!"{q} vor {other.claim.id}" outcome
    [priorityId] literalExclusion excludedPriorityAt,
   branch "late-creditor-has-priority" s!"{q} vor {other.claim.id}" outcome
    [priorityId, lateId, rankId] equivalent f.late.assertion.made.time,
   branch "late-protected-debt-rank-bars-priority" s!"{q} und {other.claim.id}"
    "Zwischen den hier verglichenen Verbindlichkeiten aus Pflichtteilsrecht, Vermächtnis oder Auflage gibt der Rang dem spät geltend machenden Gläubiger keinen Vorrang."
    [rankId, priorityId] (.all [comparable, f.late.equivalentBy c.asOf, s.claim.debt.origin.protectedDebt,
      .deny (other.rankAllowsPriority s.claim)]) f.late.assertion.made.time]

def Facts.amounts (f : Facts) (account : Account) : List (Branch String) :=
  let s := f.late.summons
  let c := s.context
  let subject := s.claim.subject
  let eligible := f.entitledToRestriction c.asOf
  let surplus := Guard.all [eligible,
    account.certifiedComparison "Ein für die Befriedigung des Gläubigers nutzbarer Überschuss besteht"
      (0 < account.enforceableFromSurplus)]
  let refusalText := if account.balancesVerified == .yes then
    s!"Der Erbe kann Befriedigung in Höhe von {account.refusable} geprüften Rechnungseinheiten wegen Erschöpfung des Nachlasses verweigern."
    else "Der bezifferte Umfang der Verweigerung hängt von der noch offenen Saldenprüfung ab."
  let surplusText := if account.balancesVerified == .yes then
    s!"Der Überschuss von {account.surplus} Rechnungseinheiten ist zur Befriedigung im Wege der Zwangsvollstreckung nach Bereicherungsrecht herauszugeben. Der rechnerische Zugriff für diese Forderung beträgt höchstens {account.enforceableFromSurplus}."
    else "Ob ein herauszugebender Überschuss für diesen Anspruch besteht, hängt von der noch offenen Saldenprüfung ab."
  [branch "refusal-limited-to-unfunded-amount" subject
    refusalText
    [denialId] (.all [eligible, account.certifiedComparison "Befriedigung aus dem Nachlass reicht nicht für die ganze Forderung"
      (0 < account.refusable)]),
   branch "surplus-for-enforcement" subject
    surplusText [remainderId] surplus] ++
  f.valuePayment.elim [] (fun v => [branch "value-payment-averts-surrender" v.asset
    "Die wirksame Wertzahlung wendet die Herausgabe dieses noch vorhandenen Nachlassgegenstands ab."
    [replacementId, remainderId] (.all [surplus, v.qualified c,
      match v.payment.time with
      | some paymentAt => f.entitledToRestriction paymentAt
      | none => .fact "Beschränkung zum Zeitpunkt der Wertzahlung belegt" .unknown [replacementId]]) v.payment.time])

def Facts.findings (f : Facts) : List (Branch String) :=
  let s := f.late.summons
  f.late.findings ++
  [branch "creditor-exclusion-proved" s.claim.subject
    "Ein wirksamer gerichtlicher Ausschluss ist für diesen Forderungsausschnitt belegt."
    [denialId] (f.excludedBy s.context.asOf) (f.exclusion.bind (·.excluded.time))] ++
  f.competitor.elim [] f.priority ++
  (match f.account with
   | some account => f.amounts account
   | none => [branch "estate-exhaustion-open" s.claim.subject
       "Der Umfang der Verweigerung und ein etwaiger Zugriff auf den Überschuss bedürfen der Saldenprüfung."
       [denialId, remainderId] (.all [f.entitledToRestriction s.context.asOf,
         .fact "Vollständige rechtsgeprüfte Salden zu diesem Haftungsumfang" .unknown [denialId, remainderId]])]) ++
  f.judgment.elim [] (fun j => [branch "final-judgment-counts-as-satisfaction" j.otherCreditor
    "Gegenüber dem bezeichneten anderen Gläubiger wirkt die rechtskräftige Verurteilung wie Befriedigung."
    [judgmentId, denialId] (.all [j.qualified s,
      match j.final.time with
      | some t => f.entitledToRestriction t
      | none => .fact "Ausschluss oder Gleichstellung bei Eintritt der Rechtskraft geprüft" .unknown [judgmentId]]) j.final.time])

def Facts.toPackageCase (f : Facts) : PackageCase := packageCase f.late.summons.context f.findings
  ["Forderungsanmeldung, rechtswirksamer Ausschluss, späte Geltendmachung, Rang, Zahlung und deren Wirkungen werden getrennt geprüft.",
   "Die Bereicherungsvorschriften, die konkrete Zwangsvollstreckung, der genaue Insolvenzrang und die Kollisionslage nach § 2013 benötigen gesonderte Rechtsbefunde."]

end Settlement

namespace Administration

inductive Measure where
  | administration | estateInsolvency | securityCurator | applicationOnly | refusal
  deriving BEq, Repr

structure Event where
  id : String
  estate : String
  kind : Measure
  decreed : Observed := {}
  validDecision : Evidence := .unknown
  purposeSatisfaction : Evidence := .unknown
  stillOperativeAtAssessment : Evidence := .unknown
  deriving Repr

def Event.triggered (e : Event) (c : Estate) : Guard := .all [
  .check "Gerichtliche Maßnahme ist demselben Nachlass zugeordnet" (!e.id.isEmpty && e.estate == c.estate),
  (match e.kind with
   | .administration => .fact "Nachlassverwaltung gerade zur Befriedigung der Nachlassgläubiger angeordnet"
        e.purposeSatisfaction [limitationId]
   | .estateInsolvency => .check "Es handelt sich um die gerichtliche Eröffnung des Nachlassinsolvenzverfahrens" true
   | _ => .check "Maßnahme ist Anordnung der Nachlassverwaltung oder Eröffnung der Nachlassinsolvenz" false),
  c.observe e.decreed "Der konkrete Beschluss wurde wirksam erlassen" c.asOf [limitationId],
  .fact "Zuständiges Gericht und Wirksamkeit des Beschlusses rechtlich geprüft" e.validDecision [limitationId],
  .fact "Nachlassverwaltung oder Eröffnungswirkung besteht am Bewertungszeitpunkt fort"
    e.stillOperativeAtAssessment [limitationId]]

theorem Event.trigger_requires_estate_separation (e : Event) (c : Estate)
    (triggered : (e.triggered c).Holds true) :
    e.kind = .administration ∨ e.kind = .estateInsolvency := by
  simp only [Event.triggered, Guard.all, Guard.Holds, if_true] at triggered
  have properKind := triggered.2.1
  cases kind : e.kind with
  | administration => exact Or.inl rfl
  | estateInsolvency => exact Or.inr rfl
  | securityCurator | applicationOnly | refusal =>
    rw [kind] at properKind
    change Evidence.no = Evidence.yes at properKind
    cases properKind

structure Facts where
  context : Estate
  heir : Party
  debt : Debt
  measure : Event
  access : AccessToRestriction := {}
  deriving Repr

def Facts.limitation (f : Facts) : Guard := .all [f.context.contextAt f.context.asOf,
  f.heir.qualified f.context [liabilityId, limitationId], f.debt.inEstate f.context f.heir,
  f.measure.triggered f.context, f.access.general [limitationId]]

def Facts.findings (f : Facts) : List (Branch String) :=
  [branch "liability-limited-to-estate" f.debt.id
    "Die Haftung des Erben für diese Nachlassverbindlichkeit ist aufgrund der gerichtlichen Maßnahme auf den Nachlass beschränkt."
    [limitationId, liabilityId] f.limitation f.measure.decreed.time]

def Facts.toPackageCase (f : Facts) : PackageCase := packageCase f.context f.findings
  ["§ 1975 prüft die Beschränkung für diesen Nachlass und diese Verbindlichkeit. Andere Einreden, unbeschränkte Haftung, Gläubigerzugriff und Wirkungen nach Beendigung gehören zu gesonderten Prüfungen."]

end Administration
namespace Examples

private def ctx (id description : String) : Estate := ⟨id, description, "E", "Nachlass N", 2, 100, .yes, .yes⟩
private def heir : Party := ⟨"H", .yes⟩
private def debt (origin : Origin := .decedent) (id : String := "F") (creditor : String := "G") : Debt :=
  ⟨id, "Nachlass N", "H", creditor, origin, .yes⟩
private def claim (origin : Origin := .decedent) (reach : Reach := .general)
    (extent : String := "allgemeine Forderung") : Claim := ⟨debt origin, extent, reach, .yes⟩
private def access : AccessToRestriction := ⟨.no, .no, .no, .no⟩

private def baseline : Basic.Facts :=
  ⟨ctx "E1967-decedent-debt" "Zum Todeszeitpunkt bestand eine offene Darlehensschuld des Erblassers E. H ist Erbe.", heir, debt⟩

private def debtAsHeir : Basic.Facts :=
  ⟨ctx "E1967-heir-as-such" "Ein wirksames Vermächtnis begründet eine Verbindlichkeit gerade für H als Erben.",
    heir, debt (.heirAsSuch .legacy)⟩

private def personalDebt : Basic.Facts :=
  ⟨ctx "E1967-personal-debt" "H hatte privat eine eigene Schuld und schloss sie unabhängig von der Erbschaft. Bezeichnet ist nur diese Eigenverbindlichkeit.",
    heir, debt .personalOfHeir⟩

private def originOpen : Basic.Facts :=
  ⟨ctx "E1967-origin-open" "Eine Verbindlichkeit ist belegt. Ihre Zuordnung zum Nachlass oder als Eigenverbindlichkeit des H ist unklar.",
    heir, debt .unsettled⟩

private def burial : Basic.Funeral := {
  context := ctx "E1968-funeral-payment" "Belegte angemessene Kosten der Beisetzung des E sind bei t=6 entstanden. Wer selbst Erstattung verlangen darf, ist gesondert offen."
  heir
  expense := "Beisetzung von E"
  burialOfDecedent := .yes
  qualifiesAsBurialCost := .yes
  expenseOccurred := .at 6 }

private def nonFuneral : Basic.Funeral := { burial with
  context := ctx "E1968-unrelated-expense" "Die Rechnung betrifft die Beisetzung einer anderen Person und gehört nicht zu diesem Begräbnis."
  burialOfDecedent := .no }

private def inQuestion : Basic.Funeral := { burial with
  context := ctx "E1968-cost-scope-open" "Die Kostenposition entstand. Ob sie zu den rechtlich zu tragenden Begräbniskosten gehört, bleibt offen."
  qualifiesAsBurialCost := .unknown }

private def ordinarySupport : ThirtyDays.Facts := {
  context := ctx "E1969-usual-maintenance" "M gehörte beim Tod des E als Familienangehörige zu seinem Hausstand und wurde weiterlaufend von E unterhalten. Die begehrte Leistung liegt im bisherigen Umfang und Zeitraum."
  heir
  relative := "M"
  item := .provision "laufende Verpflegung"
  toBeProvidedAt := 10
  familyMember := .yes
  inHouseholdAtDeath := .yes
  receivedMaintenanceAtDeath := .yes
  itemAndExtentPreviouslyCovered := .yes
  window := ⟨some 2, some 3, some 33, .yes⟩
  testamentChangesThisItem := .no }

private def dwellingUse : ThirtyDays.Facts := { ordinarySupport with
  context := ctx "E1969-dwelling" "Die gesetzlich geschützte Familienangehörige möchte weiter in den genau bezeichneten bisherigen Wohnräumen leben."
  item := .dwelling "Wohnung W" }

private def householdUse : ThirtyDays.Facts := { ordinarySupport with
  context := ctx "E1969-household-goods" "Die Berechtigte möchte in der gesetzlichen Phase den bislang mitbenutzten Haushaltsgegenstand weiter nutzen."
  item := .householdObject "Kühlschrank K" }

private def outsideHousehold : ThirtyDays.Facts := { ordinarySupport with
  context := ctx "E1969-outside-household" "E unterstützte M finanziell, M gehörte beim Tod jedoch nicht zu seinem Hausstand."
  inHouseholdAtDeath := .no }

private def notSupportedBefore : ThirtyDays.Facts := { ordinarySupport with
  context := ctx "E1969-no-prior-maintenance" "M gehörte zum Hausstand des E, von E erhielt sie zur Todeszeit keinen Unterhalt."
  receivedMaintenanceAtDeath := .no }

private def endedSupport : ThirtyDays.Facts := { ordinarySupport with
  context := ctx "E1969-period-ended" "Der gesetzliche Zeitraum ist am Tag der begehrten Leistung abgelaufen. Die erste Marke außerhalb des Zeitraums ist t=33."
  toBeProvidedAt := 33 }

private def substantiveVariation : ThirtyDays.Facts := { ordinarySupport with
  context := ctx "E1969-testamentary-variation" "Eine gesondert als wirksam beurteilte letztwillige Anordnung ändert gerade die gesetzliche Verpflegungsleistung an M."
  testamentChangesThisItem := .yes }

private def variationUnknown : ThirtyDays.Facts := { ordinarySupport with
  context := ctx "E1969-variation-open" "Ein möglicherweise einschlägiges Testament ist vorhanden. Ob es den Anspruch wirksam abändert, ist offen."
  testamentChangesThisItem := .unknown }

private def summons (id description : String) : Summons.Facts := {
  context := ctx id description
  heir
  claim := claim
  proceeding := ⟨"Glaeubigeraufgebot-1", "Nachlass N", .at 8, .yes⟩
  interests := ⟨[], .yes⟩ }

private def secured (id description : String) (group : Summons.InterestKind)
    (subject : Reach) : Summons.Facts := { summons id description with
  claim := claim .decedent subject "bezeichneter Ausschnitt"
  interests := ⟨[⟨"F", "G", "Grundstück X", group, .yes⟩], .yes⟩ }

private def pledge : Summons.Facts := secured "E1971-pledge" "Das Recht aus Pfand ist für die Befriedigung gerade aus dem belasteten Nachlassgegenstand belegt."
  .pledge (.concerning "Grundstück X" .satisfaction)

private def comparablePledge : Summons.Facts := secured "E1971-insolvency-equivalent" "Das Recht ist im Insolvenzverfahren einem Pfandrecht gleichgestellt. Der Gläubiger verlangt Befriedigung aus dem zugeordneten Gegenstand."
  .equivalentToPledge (.concerning "Grundstück X" .satisfaction)

private def realEstateLevy : Summons.Facts := secured "E1971-immovable-execution" "Die Gläubigerin besitzt das gesetzlich beschriebene Recht auf Befriedigung aus dem Grundstück bei der Immobiliarzwangsvollstreckung."
  .immovableExecution (.concerning "Grundstück X" .satisfaction)

private def priorityNotice : Summons.Facts := secured "E1971-priority-notice" "Der Anspruch ist durch eine Vormerkung gerade am Grundstück X gesichert. Gegenstand der Prüfung ist die Rechtsstellung an X."
  .priorityNotice (.concerning "Grundstück X" .preservedRight)

private def separation : Summons.Facts := secured "E1971-separation" "Ein Aussonderungsrecht besteht für den bezeichneten Gegenstand und wird gerade hierfür geltend gemacht."
  .separationInInsolvency (.concerning "Grundstück X" .preservedRight)

private def otherAsset : Summons.Facts := secured "E1971-wrong-asset" "Das Pfandrecht betrifft X. Geprüft wird die Befriedigung aus Y bei vollständiger Sicherheitenakte."
  .pledge (.concerning "Grundstück Y" .satisfaction)

private def personalRest : Summons.Facts := secured "E1971-general-unsecured-rest" "Dieselbe Forderung wird hier nur hinsichtlich ihres ungesicherten persönlichen Teils gegen H geprüft. Das Pfand am bezeichneten Gegenstand bleibt bestehen."
  .pledge .general

private def interestsUnknown : Summons.Facts := { pledge with
  context := ctx "E1971-unverified-security" "Die Behauptung eines Rechts am konkreten Gegenstand ist in der unvollständigen Akte nicht abschließend geprüft."
  interests := { completeForExtent := .unknown } }

private def legacy : Summons.Facts := { (summons "E1972-legacy" "Das Begehren bezieht sich auf ein wirksam angeordnetes Vermächtnis im eröffneten Aufgebotsverfahren.") with
  claim := claim (.heirAsSuch .legacy) }

private def compulsoryShare : Summons.Facts := { legacy with
  context := ctx "E1972-compulsory-share" "Ein Pflichtteilsrecht wird im allgemeinen Nachlassgläubigeraufgebot geprüft."
  claim := claim (.heirAsSuch .mandatoryShare) }

private def charge : Summons.Facts := { legacy with
  context := ctx "E1972-charge" "Auflage und Berechtigung zur gerichtlichen Geltendmachung sind gesondert belegt."
  claim := claim (.heirAsSuch .testamentaryCharge) }

private def reservation : Summons.Facts := { charge with
  context := ctx "E1972-coheir-reservation" "Die Erbengemeinschaft hat geteilt. Für genau diese Auflage ist der Ausschluss nach § 2060 Nr. 1 für den Miterben gesondert belegt."
  division := some ⟨"H", "Nachlass N", .at 65, .yes⟩ }

private def actualNoExclusion (extent : String := "allgemeine Forderung") : Settlement.Exclusion :=
  ⟨"Glaeubigeraufgebot-1", "F", extent, .absent, .no⟩

private def lateSituation (s : Summons.Facts) (assertedAt : Tick) : Late.Facts := {
  summons := s
  assertion := ⟨s.claim.debt.claimant, s.claim.debt.id, "H", s.claim.extent, .at assertedAt, .yes⟩
  anchor := .ordinaryDeath .yes
  clock := ⟨some 2, some 50, .yes⟩
  knowledge := .noneThrough 100 .yes
  registration := .noneThrough 100 .yes
  access }

private def excludedCase (id description : String) : Settlement.Facts := {
  late := lateSituation (summons id description) 40
  exclusion := some ⟨"Glaeubigeraufgebot-1", "F", "allgemeine Forderung", .at 12, .yes⟩ }

private def account : Settlement.Account := ⟨100, 70, 50, .yes⟩
private def partialRefusal : Settlement.Facts := { (excludedCase "E1973-partial-refusal"
    "Der Gläubiger ist ausgeschlossen. 100 Rechnungseinheiten Nachlasswert, 70 für vorrangige nicht ausgeschlossene Gläubiger und 50 Forderungsbetrag sind belegt.") with
  account := some account }

private def exhausted : Settlement.Facts := { (excludedCase "E1973-total-exhaustion"
    "Der Nachlasswert von 60 ist durch 70 vorrangige Forderungen vollständig ausgeschöpft. Die ausgeschlossene Forderung beträgt 50.") with
  account := some ⟨60, 70, 50, .yes⟩ }

private def unknownBalances : Settlement.Facts := excludedCase "E1973-balances-open"
  "Der Ausschluss ist belegt. Nachlasswert und berichtigte oder vorrangige Forderungen sind nicht vollständig berechnet."

private def incompleteBalances : Settlement.Facts := { (excludedCase "E1973-incomplete-account"
    "Ein Saldenentwurf liegt vor. Seine Werte bilden die Rechtslage nach ausdrücklichem fachlichem Befund unvollständig ab.") with
  account := some ⟨0, 0, 0, .no⟩ }

private def failedToFileOnly : Settlement.Facts := { (excludedCase "E1973-no-registration-without-exclusion"
    "Gläubiger G unterließ die Anmeldung, ein Ausschließungsbeschluss ist ausdrücklich nicht ergangen und die Forderung wurde innerhalb der Fünfjahreszeit geltend gemacht.") with
  exclusion := some actualNoExclusion
  account := some account }

private def exclusionBeforeSummons : Settlement.Facts := { (excludedCase "E1973-exclusion-before-summons"
    "Datum des angeblichen Ausschließungsbeschlusses t=7 liegt vor der zugehörigen Aufforderung zur Anmeldung t=8.") with
  exclusion := some ⟨"Glaeubigeraufgebot-1", "F", "allgemeine Forderung", .at 7, .yes⟩
  account := some account }

private def preferred (kind : HeirBurden) (paid : Observed) (ahead : Evidence) : Settlement.Competitor :=
  ⟨debt (.heirAsSuch kind) "V" "Vermögensberechtigte V", paid, .yes, ahead⟩

private def priorityBefore : Settlement.Facts := { (excludedCase "E1973-priority-before-legacy"
    "G macht die ausgeschlossene Forderung bei t=40 geltend. Die Vermächtnisverbindlichkeit wird erst bei t=45 berichtigt.") with
  competitor := some (preferred .legacy (.at 45) .unknown) }

private def settledLegacy : Settlement.Facts := { (excludedCase "E1973-legacy-already-paid"
    "Das Vermächtnis wurde bei t=30 bereits wirksam berichtigt. G macht die ausgeschlossene Forderung erstmals bei t=40 geltend.") with
  competitor := some (preferred .legacy (.at 30) .unknown) }

private def priorityAfterExclusion : Settlement.Facts := { (excludedCase "E1973-priority-after-exclusion"
    "G verlangt Zahlung bei t=40. Der tatsächliche Ausschluss erfolgt erst bei t=52. Die konkurrierende Forderung ist noch unberichtigt.") with
  exclusion := some ⟨"Glaeubigeraufgebot-1", "F", "allgemeine Forderung", .at 52, .yes⟩
  competitor := some (preferred .legacy .absent .unknown) }

private def valuePaid : Settlement.Facts := { (excludedCase "E1973-value-paid"
    "Der Nachlass enthält einen herauszugebenden Gegenstand mit Wert 15. H leistet bei t=70 die wirksame Wertzahlung von 15.") with
  account := some account
  valuePayment := some ⟨"Gegenstand X", .yes, 15, .yes, .at 70, 15, .yes⟩ }

private def incompleteValue : Settlement.Facts := { (excludedCase "E1973-value-payment-insufficient"
    "Der Gegenstand hat den belegt maßgeblichen Wert 15, dem Wert wird jedoch nur eine Zahlung von 14 zugeordnet.") with
  account := some account
  valuePayment := some ⟨"Gegenstand X", .yes, 15, .yes, .at 70, 14, .yes⟩ }

private def finalOrder : Settlement.Facts := { (excludedCase "E1973-final-judgment"
    "H wird zur Befriedigung des ausgeschlossenen G verurteilt. Das Urteil ist bei t=75 rechtskräftig. Die Wirkung wird gegenüber der weiteren Nachlassgläubigerin K geprüft.") with
  judgment := some ⟨"Nachlass N", "H", "G", "F", "allgemeine Forderung", "K", .at 75, .yes, .yes⟩ }

private def appealOpen : Settlement.Facts := { (excludedCase "E1973-finality-open"
    "Ein einschlägiges Urteil ist bekannt, seine Rechtskraft bei Bewertung ist noch offen.") with
  judgment := some ⟨"Nachlass N", "H", "G", "F", "allgemeine Forderung", "K", {}, .yes, .yes⟩ }

private def liabilityBar : Settlement.Facts := { partialRefusal with
  late := { partialRefusal.late with
    summons := summons "E1973-unrestricted-before-protection" "Der Ausschließungsbeschluss gilt. Bereits zuvor trat allgemeine unbeschränkte Haftung ein, und keine frühere Beschränkung ist erhalten."
    access := ⟨.yes, .no, .no, .no⟩ } }

private def preservedRestriction : Settlement.Facts := { partialRefusal with
  late := { partialRefusal.late with
    summons := summons "E1973-earlier-restriction-preserved" "Eine einzelfallbezogene Beschränkung nach § 1973 war bereits eingetreten. Später trat der rechtsgeprüfte Bestandsschutzfall nach § 2013 Abs. 1 Satz 2 ein."
    access := ⟨.yes, .no, .yes, .no⟩ } }

private def lateCase (id description : String) (assertAt : Tick := 60) : Settlement.Facts :=
  ⟨lateSituation (summons id description) assertAt, some actualNoExclusion, none, none, none, none⟩

private def lateClaim : Settlement.Facts := { (lateCase "E1974-late"
    "Erste Geltendmachung bei t=60 nach Ablauf der Fünfjahreszeit t=50. Rechtzeitige Kenntnis und eine Anmeldung fehlen ausdrücklich.") with
  account := some account
  competitor := some (preferred .legacy .absent .no) }

private def atExpiry : Settlement.Facts := lateCase "E1974-at-expiry"
  "Die erste Geltendmachung erfolgt genau bei t=50, dem belegten Ablauf der fünf Jahre." 50

private def earlyKnowledge : Settlement.Facts :=
  let f := lateCase "E1974-early-knowledge" "H kennt dieselbe Forderung bereits bei t=30 vor Ablauf der Fünfjahreszeit."
  { f with late := { f.late with knowledge := .first 30 .yes } }

private def knowledgeOpen : Settlement.Facts :=
  let f := lateCase "E1974-knowledge-open" "Ob H die Forderung vor Ablauf der Fünfjahreszeit kannte, bleibt offen."
  { f with late := { f.late with knowledge := .unknown } }

private def registered : Settlement.Facts :=
  let f := lateCase "E1974-registered-in-summons" "Wirksame Anmeldung nach geprüfter Akte bei t=53 im Aufgebotsverfahren und vor Geltendmachung t=60, wobei die Fünfjahreszeit bei t=50 ablief."
  { f with late := { f.late with registration := .registered "Glaeubigeraufgebot-1" "F" (.at 53) .yes } }

private def anotherRegistration : Settlement.Facts :=
  let f := lateCase "E1974-registration-of-other-claim"
    "Der vorgelegte Beleg betrifft eine andere Forderung. Eine vollständige Akte über die Anmeldung der geprüften Forderung fehlt."
  { f with late := { f.late with registration := .registered "Glaeubigeraufgebot-1" "andere Forderung" (.at 53) .yes } }

private def deathOrder : Late.DeathOrder := ⟨"Nachlass N", "E", "Verschollenheit-1", .at 20, .yes⟩

private def deathDeclared : Settlement.Facts :=
  let f := lateCase "E1974-death-declared" "Tod festgestellt für t=2. Todeserklärung rechtskräftig bei t=20 und rechtlicher Ablauf erst bei t=70. Geltendmachung bei t=60."
  { f with late := { f.late with
      anchor := .declarationOfDeath deathOrder
      clock := ⟨some 20, some 70, .yes⟩ } }

private def deathDateDetermined : Settlement.Facts :=
  let f := lateCase "E1974-death-time-determined" "Der Feststellungsbeschluss der Todeszeit wird bei t=20 rechtskräftig. Ablauf t=70 und erste Geltendmachung t=80 sind belegt." 80
  { f with late := { f.late with
      anchor := .determinationOfTimeOfDeath deathOrder
      clock := ⟨some 20, some 70, .yes⟩ } }

private def wrongDeadlineAnchor : Settlement.Facts :=
  let f := lateCase "E1974-wrong-clock-anchor" "Der Kalenderbeleg benutzt Todeszeit t=2 statt Rechtskraft t=20. Eine für diesen Beginn berechnete Frist fehlt."
  { f with late := { f.late with anchor := .declarationOfDeath deathOrder } }

private def lateSecured : Settlement.Facts := {
  late := lateSituation (secured "E1974-secured-slice" "Forderung erst nach fünf Jahren geltend gemacht. Gerade die Befriedigung aus X bleibt durch Pfandrecht geschützt."
    .pledge (.concerning "Grundstück X" .satisfaction)) 60
  exclusion := some (actualNoExclusion "bezeichneter Ausschnitt") }

private def lateGeneral : Settlement.Facts := {
  late := lateSituation (secured "E1974-general-unsecured-rest" "Dieselbe Forderung wird nach fünf Jahren ausnahmsweise nur für den ungesicherten allgemeinen Rest geprüft."
    .pledge .general) 60
  exclusion := some (actualNoExclusion "bezeichneter Ausschnitt") }

private def lateRanked (id description : String) (claimantKind : HeirBurden) (otherKind : HeirBurden)
    (ahead : Evidence) : Settlement.Facts :=
  let s := { (summons id description) with claim := claim (.heirAsSuch claimantKind) }
  { late := lateSituation s 60
    exclusion := some actualNoExclusion
    competitor := some (preferred otherKind .absent ahead) }

private def subordinated : Settlement.Facts := lateRanked "E1974-protected-inferior-rank"
  "Ein spät geltend gemachtes Vermächtnis steht einem ausgeschlossenen Gläubiger gleich. Sein Rang geht dem Pflichtteil im Nachlassinsolvenzverfahren nach gesonderter Rechtsprüfung nicht vor."
  .legacy .mandatoryShare .no

private def superior : Settlement.Facts := lateRanked "E1974-protected-superior-rank"
  "Ein spät geltend gemachtes Pflichtteilsrecht geht der betreffenden anderen privilegierten Verbindlichkeit im Nachlassinsolvenzverfahren nach Rechtsprüfung vor."
  .mandatoryShare .legacy .yes

private def rankUnknown : Settlement.Facts := lateRanked "E1974-protected-rank-open"
  "Beide Verbindlichkeiten sind privilegiert. Der für dieses Paar im Nachlassinsolvenzverfahren geltende Rang bleibt offen."
  .mandatoryShare .testamentaryCharge .unknown

private def admin (id description : String) (measure : Administration.Measure) : Administration.Facts := {
  context := ctx id description
  heir
  debt := debt
  measure := ⟨"Gerichtsbeschluss Z", "Nachlass N", measure, .at 20, .yes, .yes, .yes⟩
  access }

private def administration : Administration.Facts := admin "E1975-administration"
  "Gericht ordnet bei t=20 für diesen Nachlass wirksam Nachlassverwaltung zur Befriedigung der Gläubiger an. Die Maßnahme wirkt fort." .administration

private def insolvency : Administration.Facts := admin "E1975-opened-insolvency"
  "Gericht eröffnet bei t=20 wirksam die Insolvenz dieses Nachlasses. Das Verfahren ist bei Bewertung noch eröffnet." .estateInsolvency

private def applicationOnly : Administration.Facts := admin "E1975-application-only"
  "H stellte einen Antrag. Eine Anordnungs- oder Eröffnungsentscheidung ist noch nicht ergangen." .applicationOnly

private def securityCurator : Administration.Facts := admin "E1975-security-curator"
  "Eine einfache Nachlasspflegschaft wurde ausschließlich zur Sicherung bestellt." .securityCurator

private def wrongDebt : Administration.Facts := { administration with
  context := ctx "E1975-personal-debt" "Die Verwaltung des Nachlasses ist wirksam angeordnet. Gefragt ist die persönliche Eigenverbindlichkeit des Erben H."
  debt := debt .personalOfHeir }

private def earlierAssessment : Administration.Facts := { administration with
  context := { (ctx "E1975-before-order" "Die Bestellung steht bei t=20 in der Akte. Haftungsumfang wird bereits für t=15 bewertet.") with asOf := 15 } }

private def individualBar : Administration.Facts := { administration with
  context := ctx "E1975-individual-bar" "Die Verwaltung wurde angeordnet. Für gerade diese Forderung steht ein gesondert beurteiltes Haftungshindernis der Beschränkung entgegen."
  access := ⟨.no, .yes, .no, .no⟩ }

private def endUnknown : Administration.Facts := { administration with
  context := ctx "E1975-continuing-effect-open" "Anordnung und Zuständigkeit sind belegt. Ob die Nachlassverwaltung bei Bewertung fortbesteht, ist offen."
  measure := { administration.measure with stillOperativeAtAssessment := .unknown } }

def cases : List PackageCase :=
  [baseline, debtAsHeir, personalDebt, originOpen].map Basic.Facts.toPackageCase ++
  [burial, nonFuneral, inQuestion].map Basic.Funeral.toPackageCase ++
  [ordinarySupport, dwellingUse, householdUse, outsideHousehold, notSupportedBefore, endedSupport, substantiveVariation,
    variationUnknown].map ThirtyDays.Facts.toPackageCase ++
  [pledge, comparablePledge, realEstateLevy, priorityNotice, separation, otherAsset, personalRest, interestsUnknown,
    legacy, compulsoryShare, charge, reservation].map Summons.Facts.toPackageCase ++
  [partialRefusal, exhausted, unknownBalances, incompleteBalances, failedToFileOnly, exclusionBeforeSummons,
    priorityBefore, settledLegacy, priorityAfterExclusion, valuePaid, incompleteValue,
    finalOrder, appealOpen, liabilityBar, preservedRestriction, lateClaim, atExpiry, earlyKnowledge, knowledgeOpen,
    registered, anotherRegistration, deathDeclared, deathDateDetermined, wrongDeadlineAnchor, lateSecured, lateGeneral,
    subordinated, superior, rankUnknown].map Settlement.Facts.toPackageCase ++
  [administration, insolvency, applicationOnly, securityCurator, wrongDebt, earlierAssessment, individualBar,
    endUnknown].map Administration.Facts.toPackageCase

end Examples
private def supported (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun b => b.id == id && b.guard.established)

private def supportedAt (findings : List (Branch String)) (id : String) (t : Tick) : Bool :=
  findings.any (fun b => b.id == id && b.supported && b.eventAt == some t)

private def refuted (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun b => b.id == id && b.guard.established false)

private def unresolved (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun b => b.id == id && !b.guard.established && !b.guard.established false)

open Examples in
theorem debtsAndFuneralChecked :
    supported baseline.findings "heir-liable-for-estate-debt" = true ∧
    supported debtAsHeir.findings "estate-liability-classified" = true ∧
    supported debtAsHeir.findings "heir-liable-for-estate-debt" = true ∧
    refuted personalDebt.findings "heir-liable-for-estate-debt" = true ∧
    unresolved originOpen.findings "heir-liable-for-estate-debt" = true ∧
    supported burial.findings "heir-bears-funeral-expense" = true ∧
    refuted nonFuneral.findings "heir-bears-funeral-expense" = true ∧
    unresolved inQuestion.findings "heir-bears-funeral-expense" = true := by decide

open Examples in
theorem thirtyDaysChecked :
    supported ordinarySupport.findings "thirty-days-statutory-obligation" = true ∧
    supported ordinarySupport.findings "thirty-days-legacy-rules-by-analogy" = true ∧
    supported dwellingUse.findings "thirty-days-statutory-obligation" = true ∧
    supported householdUse.findings "thirty-days-statutory-obligation" = true ∧
    refuted outsideHousehold.findings "thirty-days-statutory-obligation" = true ∧
    refuted notSupportedBefore.findings "thirty-days-statutory-obligation" = true ∧
    refuted endedSupport.findings "thirty-days-statutory-obligation" = true ∧
    supported substantiveVariation.findings "thirty-days-testamentary-variation" = true ∧
    refuted substantiveVariation.findings "thirty-days-statutory-obligation" = true ∧
    unresolved variationUnknown.findings "thirty-days-statutory-obligation" = true := by decide

open Examples in
theorem summonsChecked :
    supported pledge.findings "creditors-may-be-called" = true ∧
    supported pledge.findings "creditor-summons-observed" = true ∧
    supported pledge.findings "secured-satisfaction-unaffected" = true ∧
    supported comparablePledge.findings "secured-satisfaction-unaffected" = true ∧
    supported realEstateLevy.findings "secured-satisfaction-unaffected" = true ∧
    supported priorityNotice.findings "secured-object-right-unaffected" = true ∧
    supported separation.findings "secured-object-right-unaffected" = true ∧
    refuted otherAsset.findings "secured-satisfaction-unaffected" = true ∧
    refuted personalRest.findings "secured-satisfaction-unaffected" = true ∧
    unresolved interestsUnknown.findings "secured-satisfaction-unaffected" = true ∧
    supported legacy.findings "protected-estate-liability-unaffected" = true ∧
    supported compulsoryShare.findings "protected-estate-liability-unaffected" = true ∧
    supported charge.findings "protected-estate-liability-unaffected" = true ∧
    supported reservation.findings "coheir-division-reservation" = true := by decide

open Examples in
theorem settlementChecked :
    account.refusable = 20 ∧ account.enforceableFromSurplus = 30 ∧
    supported partialRefusal.findings "refusal-limited-to-unfunded-amount" = true ∧
    supported partialRefusal.findings "surplus-for-enforcement" = true ∧
    supported exhausted.findings "refusal-limited-to-unfunded-amount" = true ∧
    refuted exhausted.findings "surplus-for-enforcement" = true ∧
    unresolved unknownBalances.findings "estate-exhaustion-open" = true ∧
    unresolved incompleteBalances.findings "refusal-limited-to-unfunded-amount" = true ∧
    unresolved incompleteBalances.findings "surplus-for-enforcement" = true ∧
    refuted failedToFileOnly.findings "refusal-limited-to-unfunded-amount" = true ∧
    refuted exclusionBeforeSummons.findings "creditor-exclusion-proved" = true ∧
    supported priorityBefore.findings "excluded-creditor-has-priority" = true ∧
    supportedAt priorityAfterExclusion.findings "excluded-creditor-has-priority" 52 = true ∧
    supportedAt priorityAfterExclusion.findings "excluded-creditor-has-priority" 40 = false ∧
    refuted settledLegacy.findings "excluded-creditor-has-priority" = true ∧
    supported valuePaid.findings "value-payment-averts-surrender" = true ∧
    refuted incompleteValue.findings "value-payment-averts-surrender" = true ∧
    supported finalOrder.findings "final-judgment-counts-as-satisfaction" = true ∧
    unresolved appealOpen.findings "final-judgment-counts-as-satisfaction" = true ∧
    supported liabilityBar.findings "creditor-exclusion-proved" = true ∧
    refuted liabilityBar.findings "refusal-limited-to-unfunded-amount" = true ∧
    supported preservedRestriction.findings "refusal-limited-to-unfunded-amount" = true := by decide

open Examples in
theorem lateCreditorChecked :
    supported lateClaim.findings "late-creditor-treated-as-excluded" = true ∧
    supported lateClaim.findings "refusal-limited-to-unfunded-amount" = true ∧
    supported lateClaim.findings "late-creditor-has-priority" = true ∧
    refuted atExpiry.findings "late-creditor-treated-as-excluded" = true ∧
    refuted earlyKnowledge.findings "late-creditor-treated-as-excluded" = true ∧
    unresolved knowledgeOpen.findings "late-creditor-treated-as-excluded" = true ∧
    refuted registered.findings "late-creditor-treated-as-excluded" = true ∧
    unresolved anotherRegistration.findings "late-creditor-treated-as-excluded" = true ∧
    supported deathDeclared.findings "five-years-at-earliest-from-final-order" = true ∧
    refuted deathDeclared.findings "late-creditor-treated-as-excluded" = true ∧
    supported deathDateDetermined.findings "five-years-at-earliest-from-final-order" = true ∧
    supported deathDateDetermined.findings "late-creditor-treated-as-excluded" = true ∧
    unresolved wrongDeadlineAnchor.findings "late-creditor-treated-as-excluded" = true ∧
    supported lateSecured.findings "late-creditor-object-right-exempt" = true ∧
    refuted lateSecured.findings "late-creditor-treated-as-excluded" = true ∧
    supported lateGeneral.findings "late-creditor-treated-as-excluded" = true := by decide

open Examples in
theorem insolvencyRankChecked :
    supported subordinated.findings "late-creditor-treated-as-excluded" = true ∧
    supported subordinated.findings "late-protected-debt-rank-bars-priority" = true ∧
    refuted subordinated.findings "late-creditor-has-priority" = true ∧
    supported superior.findings "late-creditor-has-priority" = true ∧
    unresolved rankUnknown.findings "late-creditor-has-priority" = true := by decide

open Examples in
theorem administrationChecked :
    supported administration.findings "liability-limited-to-estate" = true ∧
    supported insolvency.findings "liability-limited-to-estate" = true ∧
    refuted applicationOnly.findings "liability-limited-to-estate" = true ∧
    refuted securityCurator.findings "liability-limited-to-estate" = true ∧
    refuted wrongDebt.findings "liability-limited-to-estate" = true ∧
    refuted earlierAssessment.findings "liability-limited-to-estate" = true ∧
    refuted individualBar.findings "liability-limited-to-estate" = true ∧
    unresolved endUnknown.findings "liability-limited-to-estate" = true := by decide

def package : Package := ⟨"estate-liabilities", "BGB §§ 1967–1975 – Nachlassverbindlichkeiten und Aufgebot", Examples.cases⟩

end GermanLegalLean.BGB.EstateLiabilities
