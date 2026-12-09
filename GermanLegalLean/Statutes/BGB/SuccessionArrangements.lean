import GermanLegalLean.Statutes.BGB.IntestateSuccession

namespace GermanLegalLean.BGB.SuccessionArrangements

open Std.Internal (Rat mkRat)

private def dualId := "bgb.1934.1.spouse-relative-dual-basis"
private def dualShareId := "bgb.1934.2.separate-relative-share"
private def increaseId := "bgb.1935.1.increase-special-share"
private def stateLandId := "bgb.1936.1.land-and-residence"
private def stateFederalId := "bgb.1936.2.federal-residual-heir"
private def willAppointmentId := "bgb.1937.1.appointment-by-will"
private def disinheritanceId := "bgb.1938.1.disinheritance-without-appointment"
private def legacyId := "bgb.1939.1.legacy"
private def chargeId := "bgb.1940.1.charge"
private def inheritanceContractId := "bgb.1941.1.1.contractual-dispositions"
private def contractRecipientId := "bgb.1941.2.1.contracting-party-or-third"

structure Context where
  id : String
  description : String
  decedent : String
  estate : String
  fallAt : Tick
  asOf : Tick
  applicableText : Evidence := .unknown
  deathEstablished : Evidence := .unknown
  intestacyApplies : Evidence := .unknown
  deriving Repr

def Context.normGuard (c : Context) : Guard := .all [
  .check "Erblasser und betroffener Nachlass bezeichnet" (!c.decedent.isEmpty && !c.estate.isEmpty),
  .fact "Zeitliche Anwendbarkeit der ausgewerteten BGB-Fassung" c.applicableText]

def Context.deathGuard (c : Context) : Guard := .all [c.normGuard,
  .check s!"Erbfall bei t={c.fallAt} liegt bis zum Bewertungszeitpunkt t={c.asOf}" (c.fallAt ≤ c.asOf),
  .fact s!"Tod des Erblassers {c.decedent} im angegebenen Zeitpunkt festgestellt" c.deathEstablished]

def Context.intestate (c : Context) : Guard := .all [c.deathGuard,
  .fact "Gesetzliche Erbfolge ist für den ausgewählten Nachlass einschlägig" c.intestacyApplies]

def Context.sameEstate (c : Context) (i : IntestateSuccession.Context) : Bool :=
  c.estate == i.estate && c.decedent == i.decedent && c.fallAt == i.fallAt && c.asOf == i.asOf

def Context.toPackageCase (c : Context) (findings : List (Branch String))
    (additional : List Premise := []) (issues : List String := []) : PackageCase :=
  let premises := ((findings.flatMap fun b => b.guard.premises) ++ additional).eraseDups
  let issues := issues ++ if premises.any (·.evidence == .disputed) then
    ["Mindestens eine Fallprämisse ist widersprüchlich belegt."] else []
  ⟨c.id, c.description, findings, some c.asOf, premises, issues⟩

namespace DualHeir

structure Facts where
  context : Context
  familyCase : IntestateSuccession.Facts
  spouseId : String
  deriving Repr

structure Result where
  spouseShare : Rat
  relativesShares : List IntestateSuccession.Share
  deriving Repr

def Facts.comparison (f : Facts) : Option Result :=
  if !f.context.sameEstate f.familyCase.context || !f.familyCase.spouse.any (·.id == f.spouseId) then none
  else do
    let shares ← f.familyCase.shares
    let mine := shares.filter (·.person == f.spouseId)
    let marriage := IntestateSuccession.shareSum (mine.filter (·.stem.isEmpty))
    let relation := mine.filter (!·.stem.isEmpty)
    some ⟨marriage, relation⟩

def Facts.dual (f : Facts) : Guard := .all [f.context.intestate,
  .check "Erbfall, Bewertungszeit und bezeichnete Eheperson stimmen mit Familienakte überein"
    (f.context.sameEstate f.familyCase.context && f.familyCase.spouse.any (·.id == f.spouseId)),
  match f.comparison with
  | none => .fact "Geprüfte Ehegatten- und Verwandtenquoten für diese Person verfügbar" .unknown [dualId, dualShareId]
  | some allocated => .check "Positiver Anteil als Ehegatte und gesondert als erbberechtigter Verwandter"
      (0 < allocated.spouseShare && !allocated.relativesShares.isEmpty)]

def Facts.findings (f : Facts) : List (Branch String) :=
  let refs := [dualId, dualShareId]
  let c := f.context
  let marriage := (f.comparison.map (fun p => toString p.spouseShare)).getD "offen"
  let relative := (f.comparison.map (fun p => toString (IntestateSuccession.shareSum p.relativesShares))).getD "offen"
  [⟨"spouse-and-relative", refs, f.spouseId,
      s!"Ehegatte erbt zugleich als Verwandter. Ehegattenanteil {marriage}, Verwandtenanteil {relative}.", f.dual, some c.fallAt⟩,
   ⟨"relative-share-separate", [dualShareId], f.spouseId,
      "Die aus Verwandtschaft zufallenden Erbteile bleiben vom Ehegattenanteil getrennt.", f.dual, some c.fallAt⟩]

def Facts.toPackageCase (f : Facts) : PackageCase :=
  f.context.toPackageCase f.findings f.familyCase.toPackageCase.premises

end DualHeir

namespace Increase

inductive BurdenKind where
  | legacy | charge
  deriving BEq, DecidableEq, Repr

structure Burden where
  id : String
  kind : BurdenKind
  obligatedHeir : String
  borneUnderExaminedShare : Evidence := .unknown
  deriving Repr

structure Facts where
  context : Context
  withoutLoss : IntestateSuccession.Facts
  withLoss : IntestateSuccession.Facts
  fallenHeir : String
  increasedHeir : String
  increasedStem : List String
  lossAt : Tick
  lossLegallyEstablished : Evidence := .unknown
  increaseCausedByLoss : Evidence := .unknown
  burdens : List Burden := []
  equalizationAtIssue : Evidence := .unknown
  deriving Repr

structure Result where
  initial : Rat
  current : Rat
  increase : Rat
  lossInPlan : Bool
  deriving Repr

def Facts.plansMatch (f : Facts) : Bool :=
  f.context.sameEstate f.withoutLoss.context && f.context.sameEstate f.withLoss.context &&
    !f.fallenHeir.isEmpty && !f.increasedHeir.isEmpty && f.fallenHeir != f.increasedHeir

def Facts.comparison (f : Facts) : Option Result := do
  if !f.plansMatch then none else
    let before ← f.withoutLoss.shares
    let after ← f.withLoss.shares
    let designated := fun (s : IntestateSuccession.Share) =>
      s.person == f.increasedHeir && s.stem == f.increasedStem
    let base := IntestateSuccession.shareSum (before.filter designated)
    let current := IntestateSuccession.shareSum (after.filter designated)
    let lost := before.any (·.person == f.fallenHeir) && !(after.any (·.person == f.fallenHeir))
    some ⟨base, current, current - base, lost⟩

def Facts.qualifies (f : Facts) : Guard := .all [f.context.intestate,
  .check "Vergleich betrifft denselben Erbfall und zwei verschiedene bezeichnete gesetzliche Erben" f.plansMatch,
  .check s!"Wegfall bei t={f.lossAt} bis zum Bezugszeitpunkt" (f.lossAt ≤ f.context.asOf),
  (if f.lossAt == f.context.fallAt then
    .fact "Zeitliche Einordnung des gleich datierten Wegfalls vor oder nach dem Erbfall festgestellt" .unknown [increaseId]
    else .top),
  .fact "Rechtlich wirksamer Wegfall des bezeichneten gesetzlichen Erben" f.lossLegallyEstablished [increaseId],
  .fact "Genau dieser Wegfall verursacht die geprüfte Erbteilserhöhung" f.increaseCausedByLoss [increaseId],
  match f.comparison with
  | none => .fact "Vollständige gesetzliche Vergleichsquoten im Szenario ohne und im Szenario mit Wegfall" .unknown [increaseId]
  | some r => .check "Wegfallender Erbe scheidet aus. Ein bereits positiver Anteil des anderen Erben steigt"
      (r.lossInPlan && 0 < r.initial && 0 < r.increase)]

def Facts.findings (f : Facts) : List (Branch String) :=
  let delta := (f.comparison.map (fun r => toString r.increase)).getD "offen"
  let refs := [increaseId]
  let basis := f.qualifies
  [⟨"increased-portion-separate", refs, f.increasedHeir,
    s!"Nur die Erbteilserhöhung um {delta} gilt für die in § 1935 genannten Vermächtnisse, Auflagen und die Ausgleichungspflicht als besonderer Erbteil.",
    basis, some f.lossAt⟩,
   ⟨"increased-portion-equalization", refs, f.increasedHeir,
    s!"Für die bezeichnete Ausgleichungspflicht wird der Erhöhungsteil {delta} gesondert betrachtet.",
    .all [basis, .fact "Ausgleichungspflicht betrifft die geprüfte Zuweisung" f.equalizationAtIssue refs], some f.lossAt⟩] ++
  f.burdens.map (fun burden =>
    let kind := match burden.kind with | .legacy => "Vermächtnis" | .charge => "Auflage"
    ⟨"increased-portion-burden-" ++ burden.id, refs, burden.id,
      s!"Für dieses {kind} des bezeichneten weggefallenen oder begünstigten Erben gilt die Erhöhung {delta} als besonderer Erbteil.",
      .all [basis,
        .check "Belastung bezeichnet und dem weggefallenen oder begünstigten Erben zugeordnet"
          (!burden.id.isEmpty && (burden.obligatedHeir == f.fallenHeir || burden.obligatedHeir == f.increasedHeir)),
        .fact "Vermächtnis oder Auflage belastet den betreffenden ausgewählten Erbteil" burden.borneUnderExaminedShare refs],
      some f.lossAt⟩)

def Facts.toPackageCase (f : Facts) : PackageCase :=
  let premises := f.withoutLoss.toPackageCase.premises.map (fun p => {p with label := "Ohne Wegfall: " ++ p.label}) ++
    f.withLoss.toPackageCase.premises.map (fun p => {p with label := "Mit Wegfall: " ++ p.label})
  f.context.toPackageCase f.findings premises

end Increase

namespace StateHeir

inductive Land where
  | badenWuerttemberg | bayern | berlin | brandenburg | bremen | hamburg | hessen
  | mecklenburgVorpommern | niedersachsen | nordrheinWestfalen | rheinlandPfalz
  | saarland | sachsen | sachsenAnhalt | schleswigHolstein | thueringen
  deriving BEq, DecidableEq, Repr

def Land.label : Land → String
  | .badenWuerttemberg => "Baden-Württemberg"
  | .bayern => "Bayern"
  | .berlin => "Berlin"
  | .brandenburg => "Brandenburg"
  | .bremen => "Bremen"
  | .hamburg => "Hamburg"
  | .hessen => "Hessen"
  | .mecklenburgVorpommern => "Mecklenburg-Vorpommern"
  | .niedersachsen => "Niedersachsen"
  | .nordrheinWestfalen => "Nordrhein-Westfalen"
  | .rheinlandPfalz => "Rheinland-Pfalz"
  | .saarland => "Saarland"
  | .sachsen => "Sachsen"
  | .sachsenAnhalt => "Sachsen-Anhalt"
  | .schleswigHolstein => "Schleswig-Holstein"
  | .thueringen => "Thüringen"

inductive TerritorialFinding where
  | inLand (land : Land) | abroad | notAscertainable | unknown | disputed
  deriving BEq, DecidableEq, Repr

def TerritorialFinding.assessment (label : String) : TerritorialFinding → Guard
  | .inLand land => .fact s!"{label}: {land.label}" .yes [stateLandId]
  | .abroad => .fact (label ++ " nach rechtlicher Feststellung im Ausland") .yes [stateLandId, stateFederalId]
  | .notAscertainable => .fact (label ++ " rechtlich nicht feststellbar") .yes [stateLandId, stateFederalId]
  | .unknown => .fact (label ++ " rechtlich zugeordnet") .unknown [stateLandId, stateFederalId]
  | .disputed => .fact (label ++ " rechtlich zugeordnet") .disputed [stateLandId, stateFederalId]

inductive Beneficiary where
  | land (land : Land) | federation
  deriving BEq, DecidableEq, Repr

structure Facts where
  context : Context
  relativeEntitled : Evidence := .unknown
  spouseEntitled : Evidence := .unknown
  lifePartnerEntitled : Evidence := .unknown
  verifiedFamily : Option IntestateSuccession.Facts := none
  lastDomicileAtFall : TerritorialFinding := .unknown
  habitualResidenceAtFall : TerritorialFinding := .unknown
  deriving Repr

def Facts.externalPrivateHeir (f : Facts) : Guard := .any [
  .fact "Erbberechtigter Verwandter beim Erbfall vorhanden" f.relativeEntitled [stateLandId],
  .fact "Erbberechtigter Ehegatte beim Erbfall vorhanden" f.spouseEntitled [stateLandId],
  .fact "Erbberechtigter Lebenspartner beim Erbfall vorhanden" f.lifePartnerEntitled [stateLandId]]

def Facts.knownFamilyHeir (f : Facts) : Bool :=
  f.verifiedFamily.any fun i => f.context.sameEstate i.context && i.shares.any (!·.isEmpty)

def Facts.noPrivateHeir (f : Facts) : Guard := .all [f.context.intestate,
  .deny f.externalPrivateHeir,
  .check "Keine entgegenstehende positiv ermittelte Quote in der zugehörigen Familienakte" (!f.knownFamilyHeir)]

def Facts.territory (f : Facts) : Option Beneficiary :=
  match f.lastDomicileAtFall with
  | .inLand land => some (.land land)
  | .abroad => some .federation
  | .notAscertainable => match f.habitualResidenceAtFall with
    | .inLand land => some (.land land)
    | .abroad | .notAscertainable => some .federation
    | .unknown | .disputed => none
  | .unknown | .disputed => none

def Facts.territorialEvidence (f : Facts) : Guard :=
  let domicile := f.lastDomicileAtFall.assessment "Letzter Wohnsitz zur Zeit des Erbfalls"
  if f.lastDomicileAtFall == .notAscertainable then
    .all [domicile, f.habitualResidenceAtFall.assessment "Gewöhnlicher Aufenthalt zur Zeit des Erbfalls"]
  else domicile

def Facts.result (f : Facts) : Option Beneficiary :=
  if f.noPrivateHeir.established then f.territory else none

def Facts.findings (f : Facts) : List (Branch String) :=
  let c := f.context
  let refs := [stateLandId, stateFederalId]
  let state := Guard.all [f.noPrivateHeir, f.territorialEvidence]
  let scope := ⟨"state-requires-no-private-heir", [stateLandId], c.estate,
    "Die gesetzlichen Voraussetzungen zum Fehlen erbberechtigter Verwandter, Ehegatten und Lebenspartner sind belegt.",
    f.noPrivateHeir, some c.fallAt⟩
  let jurisdiction : Branch String := match f.territory with
    | some (.land land) => ⟨"land-inherits", refs, land.label,
      s!"Das Land {land.label} ist gesetzlicher Erbe dieses Nachlasses.", state, some c.fallAt⟩
    | some .federation => ⟨"federation-inherits", refs, "Bund",
      "Der Bund ist im territorialen Restfall gesetzlicher Erbe dieses Nachlasses.", state, some c.fallAt⟩
    | none => ⟨"state-territory-open", refs, c.estate,
      "Die territoriale Zuordnung der gesetzlichen Staatserbfolge bleibt offen.", state, some c.fallAt⟩
  [scope, jurisdiction]

def Facts.toPackageCase (f : Facts) : PackageCase :=
  let issues :=
    (if f.knownFamilyHeir && f.externalPrivateHeir.established false then
      ["Der behauptete Ausschluss privater Erben widerspricht der belegten Familienverteilung."] else []) ++
    (if !f.knownFamilyHeir && !f.externalPrivateHeir.established && !f.externalPrivateHeir.established false then
      ["Ob Verwandte, Ehegatte oder Lebenspartner erbberechtigt sind, bleibt offen."] else []) ++
    (if f.noPrivateHeir.established && f.territory.isNone then
      ["Letzter Wohnsitz oder nachrangiger gewöhnlicher Aufenthalt bleiben rechtlich unbestimmt."] else [])
  f.context.toPackageCase f.findings [] issues

end StateHeir

theorem StateHeir.Facts.result_needs_explicit_absence (f : StateHeir.Facts)
    (who : StateHeir.Beneficiary) (h : f.result = some who) :
    f.relativeEntitled = .no ∧ f.spouseEntitled = .no ∧ f.lifePartnerEntitled = .no := by
  unfold result at h
  split at h
  · rename_i eligible
    have proved := (Guard.established_iff _ true).mp eligible
    exact proved.2.1
  · contradiction

namespace Dispositions

inductive Instrument where
  | testament | inheritanceContract | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive Relationship where
  | relative | spouse | civilPartner | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive ObligatedRole where
  | heir | legatee | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive Directive where
  | appointment (beneficiary : String)
  | disinheritance (person : String) (relationship : Relationship) (appointsHeirInThisDirective : Evidence)
  | legacy (beneficiary benefit : String) (economicAdvantage appointsBeneficiaryAsHeir : Evidence)
  | charge (burdened performance : String) (role : ObligatedRole) (confersDirectPerformanceRight : Evidence)
  | lawSelection (system : String)
  deriving Repr

def Directive.label : Directive → String
  | .appointment _ => "Erbeinsetzung"
  | .disinheritance _ _ _ => "Ausschluss von der gesetzlichen Erbfolge"
  | .legacy _ _ _ _ => "Vermächtnis"
  | .charge _ _ _ _ => "Auflage"
  | .lawSelection _ => "Wahl des anzuwendenden Erbrechts"

def Directive.key : Directive → String
  | .appointment _ => "appointment"
  | .disinheritance _ _ _ => "disinheritance"
  | .legacy _ _ _ _ => "legacy"
  | .charge _ _ _ _ => "charge"
  | .lawSelection _ => "law-choice"

def Directive.subject : Directive → String
  | .appointment person | .disinheritance person _ _ | .legacy person _ _ _ | .charge person _ _ _ => person
  | .lawSelection system => system

def Directive.testamentSource : Directive → Option String
  | .appointment _ => some willAppointmentId
  | .disinheritance _ _ _ => some disinheritanceId
  | .legacy _ _ _ _ => some legacyId
  | .charge _ _ _ _ => some chargeId
  | .lawSelection _ => none

def Directive.contractSource (d : Directive) : Option String :=
  match d with | .disinheritance _ _ _ => none | _ => some inheritanceContractId

def Directive.contractBeneficiary : Directive → Option String
  | .appointment person | .legacy person _ _ _ => some person
  | _ => none

def Directive.content (d : Directive) (decedent : String) : Guard :=
  let otherPerson := Guard.check "Betroffene Person ist bezeichnet und vom Erblasser verschieden"
    (!d.subject.isEmpty && d.subject != decedent)
  match d with
  | .appointment _ => otherPerson
  | .disinheritance _ r appoints =>
    let relationship := match r with
      | .relative | .spouse | .civilPartner => .yes
      | .other => .no
      | .unknown => .unknown
      | .disputed => .disputed
    .all [otherPerson, .fact "Betroffener ist Verwandter, Ehegatte oder Lebenspartner" relationship [disinheritanceId],
      .deny (.fact "Diese Ausschlussanordnung setzt zugleich einen Erben ein" appoints [disinheritanceId])]
  | .legacy _ benefit advantage appoints => .all [otherPerson,
    .check "Bezeichneter Vorteil ist identifiziert" (!benefit.isEmpty),
    .fact "Zugewandter Vorteil ist ein Vermögensvorteil" advantage [legacyId],
    .deny (.fact "Bedachter wird durch diese Zuwendung als Erbe eingesetzt" appoints [legacyId])]
  | .charge _ performance role grantsRight =>
    let authorizedBurdened := match role with
      | .heir | .legatee => .yes
      | .other => .no
      | .unknown => .unknown
      | .disputed => .disputed
    .all [otherPerson, .check "Leistung der Auflage bezeichnet" (!performance.isEmpty),
      .fact "Beschwerter ist in der betrachteten Anordnung Erbe oder Vermächtnisnehmer" authorizedBurdened [chargeId],
      .deny (.fact "Anordnung wendet einem anderen ein eigenes Recht auf diese Leistung zu"
        grantsRight [chargeId])]
  | .lawSelection system => .check "Gewählte Rechtsordnung konkret bezeichnet" (!system.isEmpty)

structure LegalAssessment where
  instrumentEffectiveAtFall : Evidence := .unknown
  assessmentTime : Option Tick := none
  heirshipInThisEstate : Evidence := .unknown
  exclusionFromStatutorySuccession : Evidence := .unknown
  legacyClaimEstablished : Evidence := .unknown
  legacyClaimAt : Option Tick := none
  benefitAlreadyTransferred : Evidence := .unknown
  benefitTransferAt : Option Tick := none
  chargeDutyEstablished : Evidence := .unknown
  chargeDutyAt : Option Tick := none
  electionEffectiveUnderConflictLaw : Evidence := .unknown
  deriving Repr

structure Facts where
  context : Context
  instrumentId : String
  declaredAt : Tick
  instrument : Instrument
  directive : Directive
  otherContractingParty : Option String := none
  declarationEstablished : Evidence := .unknown
  attributedToDecedent : Evidence := .unknown
  meaningAssessed : Evidence := .unknown
  assessment : LegalAssessment := {}
  deriving Repr

def Facts.kindIs (f : Facts) (kind : Instrument) : Guard :=
  let finding := match f.instrument with
    | .unknown => .unknown
    | .disputed => .disputed
    | actual => if actual == kind then .yes else .no
  .fact s!"Verfügungstyp für Urkunde {f.instrumentId}: {reprStr kind}" finding
    (f.directive.testamentSource.toList ++ f.directive.contractSource.toList)

def Facts.mode (f : Facts) (kind : Instrument) (provided : Option String) : Guard := .all [f.context.normGuard,
  .check "Anordnungsinstrument identifiziert" (!f.instrumentId.isEmpty),
  .check "Ausgewählter Anordnungstyp von der geprüften Vorschrift erfasst" provided.isSome,
  f.kindIs kind, f.directive.content f.context.decedent]

def Facts.willMode (f : Facts) : Guard := f.mode .testament f.directive.testamentSource

def Facts.contractMode (f : Facts) : Guard := f.mode .inheritanceContract f.directive.contractSource

def Facts.counterparty (f : Facts) (beneficiary : String) (test : Bool) : Guard :=
  match f.otherContractingParty with
  | none => .fact "Andere Vertragspartei des Erbvertrags identifiziert" .unknown [contractRecipientId]
  | some other => .check s!"Bedachter {beneficiary} als {if test then "anderer Vertragschließender" else "Dritter"}"
    (!other.isEmpty && other != f.context.decedent && ((beneficiary == other) == test))

def Facts.targetRole (f : Facts) : Guard := match f.directive.contractBeneficiary with
  | none => .top
  | some beneficiary => .any [f.counterparty beneficiary true, f.counterparty beneficiary false]

def Facts.methodRules (f : Facts) : List (Branch String) :=
  let law := f.directive.label
  let subject := f.directive.subject
  let will := f.directive.testamentSource.toList.map (fun src =>
    ⟨"will-" ++ f.directive.key, [src], subject,
      s!"{law} ist als Anordnung durch einseitige Verfügung von Todes wegen vorgesehen.", f.willMode, none⟩)
  let contract := f.directive.contractSource.toList.map (fun src =>
    ⟨"contract-" ++ f.directive.key, [src], subject,
      s!"{law} ist ein gesetzlich vorgesehener Inhalt eines Erbvertrags.", f.contractMode, none⟩)
  let roles := match f.directive.contractBeneficiary with
    | none => []
    | some beneficiary => [
      ⟨"beneficiary-other-party", [contractRecipientId], beneficiary,
        "Der andere Vertragschließende kann mit Erbeinsetzung oder Vermächtnis bedacht werden.",
        .all [f.contractMode, f.counterparty beneficiary true], none⟩,
      ⟨"beneficiary-third-party", [contractRecipientId], beneficiary,
        "Ein Dritter kann mit Erbeinsetzung oder Vermächtnis bedacht werden.",
        .all [f.contractMode, f.counterparty beneficiary false], none⟩]
  will ++ contract ++ roles

def Facts.arrangementSources (f : Facts) : List String :=
  (match f.instrument with
    | .testament => f.directive.testamentSource.toList
    | .inheritanceContract => f.directive.contractSource.toList ++ f.directive.contractBeneficiary.toList.map (fun _ => contractRecipientId)
    | _ => f.directive.testamentSource.toList ++ f.directive.contractSource.toList).eraseDups

def Facts.declaration (f : Facts) : Guard :=
  let refs := f.arrangementSources
  .all [.any [f.willMode, .all [f.contractMode, f.targetRole]],
    .check s!"Anordnung bei t={f.declaredAt} bis Bewertungszeitpunkt erfasst" (f.declaredAt ≤ f.context.asOf),
    .fact "Diese Anordnung ist tatsächlich erklärt und im bezeichneten Instrument nachweisbar" f.declarationEstablished refs,
    .fact "Die Anordnung ist dem Erblasser zurechenbar" f.attributedToDecedent refs,
    .fact "Die Bedeutung dieser konkreten Anordnung wurde ausgelegt" f.meaningAssessed refs]

def Facts.validity (f : Facts) : Guard :=
  let refs := f.arrangementSources
  .all [f.declaration, f.context.deathGuard,
    .check "Anordnung vor dem Erbfall getroffen" (f.declaredAt < f.context.fallAt),
    .fact "Diese konkrete Anordnung war nach externem Befund beim Erbfall wirksam"
      f.assessment.instrumentEffectiveAtFall refs,
    match f.assessment.assessmentTime with
    | some t => .check s!"Externe Beurteilung bei t={t} nach oder bei Erbfall und bis zum Bezugspunkt"
        (f.context.fallAt ≤ t ∧ t ≤ f.context.asOf)
    | none => .fact "Zeit der externen Wirksamkeitsbeurteilung festgestellt" .unknown refs]

def Facts.effect (f : Facts) : List (Branch String) :=
  let refs := f.arrangementSources
  let stage := f.validity
  let target := f.directive.subject
  let report := fun id text evidence time =>
    let occurrence := match time with
      | some atTime => .check s!"Belegter Wirkungszeitpunkt t={atTime} ab Erbfall und bis Bezugspunkt"
          (f.context.fallAt ≤ atTime ∧ atTime ≤ f.context.asOf)
      | none => .top
    (⟨id, refs, target, text,
      .all [stage, .fact "Konkrete Rechtsfolge nach ihren zusätzlichen Vorschriften extern belegt" evidence refs,
        occurrence], time⟩ : Branch String)
  match f.directive with
  | .appointment _ => [report "effective-heirship-assessment"
      "Gesondert belegter Erbanfall durch diese Erbeinsetzung für die bezeichnete Person."
      f.assessment.heirshipInThisEstate (some f.context.fallAt)]
  | .disinheritance _ _ _ => [report "effective-exclusion-assessment"
      "Der Ausschluss gerade dieser Person von der gesetzlichen Erbfolge ist gesondert festgestellt."
      f.assessment.exclusionFromStatutorySuccession (some f.context.fallAt)]
  | .legacy _ benefit _ _ => [
    report "legacy-claim-assessment" s!"Anspruch auf Leistung des vermachten Vorteils {benefit} ist gesondert festgestellt."
      f.assessment.legacyClaimEstablished f.assessment.legacyClaimAt,
    report "legacy-transfer-assessment" s!"Übertragung des vermachten Vorteils {benefit} ist als eigenes Ereignis festgestellt."
      f.assessment.benefitAlreadyTransferred f.assessment.benefitTransferAt]
  | .charge _ performance _ _ => [
    report "charge-duty-assessment"
      s!"Die Leistungspflicht bezüglich {performance} aus der Auflage ist gesondert festgestellt."
      f.assessment.chargeDutyEstablished f.assessment.chargeDutyAt,
    ⟨"charge-no-direct-claim", refs, target,
      "Diese Auflage wendet einem Dritten kein eigenes Recht auf die Leistung zu. Vollziehungsrechte sind gesondert zu beurteilen.",
      stage, some f.context.fallAt⟩]
  | .lawSelection system => [report "choice-applicable-assessment"
      s!"Die gesondert geprüfte Rechtswahl zugunsten {system} ist für die Erbfolge wirksam."
      f.assessment.electionEffectiveUnderConflictLaw (some f.context.fallAt)]

def Facts.findings (f : Facts) : List (Branch String) :=
  let refs := f.arrangementSources
  f.methodRules ++ [
    ⟨"documented-arrangement", refs, f.instrumentId,
      s!"Die konkrete Anordnung wurde als {f.directive.label} dokumentiert und eingeordnet.",
      f.declaration, some f.declaredAt⟩,
    ⟨"external-validity-assessment", refs, f.instrumentId,
      "Die weiteren Voraussetzungen der Wirksamkeit dieser Anordnung sind beim Erbfall gesondert positiv festgestellt.",
      f.validity, f.assessment.assessmentTime⟩] ++ f.effect

def Facts.toPackageCase (f : Facts) : PackageCase := f.context.toPackageCase f.findings

end Dispositions

namespace Examples

private def ctx (id description : String) : Context :=
  ⟨id, description, "E", "Nachlass N", 10, 20, .yes, .yes, .yes⟩

private def familyContext : IntestateSuccession.Context :=
  ⟨"Familie", "Die Vergleichspläne betreffen denselben Erbfall.", "E", "Nachlass N", 10, 20, .yes, .yes, .yes⟩

private def alive (id : String) : IntestateSuccession.Person := ⟨id, { atFall := .living }⟩
private def died (id : String) : IntestateSuccession.Person := ⟨id, { atFall := .predeceased }⟩
private def stem (id : String) (children : List IntestateSuccession.Tree := []) : IntestateSuccession.Tree :=
  .line id .yes .yes children

private def baselineFamily : IntestateSuccession.Family := {
  legalRelationshipsReviewed := .yes
  descendants := ⟨[], .yes⟩
  parents := { noEligibleSecondOrder := .yes }
  grandparents := { noEligibleThirdOrder := .yes } }

private def relatedSpouseFamily : IntestateSuccession.Facts := {
  context := familyContext
  family := { baselineFamily with
    people := [died "M", died "V", died "H", alive "S", alive "C"]
    parents := ⟨some (stem "M" [stem "C"], stem "V" [stem "H" [stem "S"]]), .yes, .unknown⟩ }
  spouse := some {
    id := "S"
    existingMarriageAtFall := .yes
    divorceRequirements := .no
    decedentEntitledToAnnulment := .no
    separationOfProperty := .no
    adjustmentUnder1371 := .noneEstablished }
  spouseHistoryClosed := .yes }

private def relatedSpouse : DualHeir.Facts := {
  context := ctx "E1934-dual" "S überlebt als Ehegatte und ist über V und H zugleich erbberechtigte Nichte. C gehört einem anderen Elternstamm an."
  familyCase := relatedSpouseFamily
  spouseId := "S" }

private def onlySpouse : DualHeir.Facts := { relatedSpouse with
  context := ctx "E1934-spouse-only-basis" "S überlebt als Ehegatte. Im betreffenden Elternstamm ist U und keine Verwandtschaftsposition für S belegt."
  familyCase := { relatedSpouseFamily with family := { relatedSpouseFamily.family with
    people := alive "U" :: relatedSpouseFamily.family.people
    parents := ⟨some (stem "M" [stem "C"], stem "V" [stem "H" [stem "U"]]), .yes, .unknown⟩ } } }

private def spouseRelationOpen : DualHeir.Facts := { relatedSpouse with
  context := ctx "E1934-family-open" "Ehegatte und behaupteter Familienpfad sind bezeichnet. Vollständigkeit des Elternstamms ist unbekannt."
  familyCase := { relatedSpouseFamily with family := { relatedSpouseFamily.family with
    parents := { relatedSpouseFamily.family.parents with legalParentRolesComplete := .unknown } } } }

private def unrelatedEstate : DualHeir.Facts := { relatedSpouse with
  context := { (ctx "E1934-wrong-estate" "Der verfügbare Quotenplan betrifft einen anderen Nachlass.") with estate := "Nachlass X" } }

private def noLossPlan : IntestateSuccession.Facts := {
  context := familyContext
  family := { baselineFamily with
    people := [alive "A", alive "B", alive "K"]
    descendants := ⟨[stem "A", stem "B"], .yes⟩ }
  spouseHistoryClosed := .yes }

private def legalLossPlan : IntestateSuccession.Facts := { noLossPlan with
  family := { noLossPlan.family with descendants := ⟨[stem "A", .line "B" .no .yes []], .yes⟩ } }

private def increasedAfter : Increase.Facts := {
  context := ctx "E1935-after-fall" "B scheidet erst nach Erbfall nach gesonderter Rechtsprüfung aus. A steigt im gleichen Kinderstamm von der Hälfte auf den ganzen Nachlass."
  withoutLoss := noLossPlan
  withLoss := legalLossPlan
  fallenHeir := "B"
  increasedHeir := "A"
  increasedStem := ["A"]
  lossAt := 12
  lossLegallyEstablished := .yes
  increaseCausedByLoss := .yes
  burdens := [⟨"V-B", .legacy, "B", .yes⟩, ⟨"A-A", .charge, "A", .yes⟩, ⟨"V-C", .legacy, "C", .yes⟩]
  equalizationAtIssue := .yes }

private def increasedBefore : Increase.Facts := { increasedAfter with
  context := ctx "E1935-before-fall" "B verstirbt vor Erbfall ohne eigenen eintretenden Stamm. Der Vergleich isoliert die Erhöhung des schon im Vergleich berufenen A."
  withLoss := { legalLossPlan with family := { legalLossPlan.family with
    people := [alive "A", died "B"]
    descendants := ⟨[stem "A", stem "B"], .yes⟩ } }
  lossAt := 7 }

private def substituteOnly : Increase.Facts := { increasedBefore with
  context := ctx "E1935-substitute-only" "K tritt in den Stamm des vorverstorbenen B ein. Der Erbteil des anderen gesetzlichen Erben A bleibt eine Hälfte."
  withLoss := { legalLossPlan with family := { legalLossPlan.family with
    people := [alive "A", died "B", alive "K"]
    descendants := ⟨[stem "A", stem "B" [stem "K"]], .yes⟩ } } }

private def causationOpen : Increase.Facts := { increasedAfter with
  context := ctx "E1935-causation-open" "Die Quoten unterscheiden sich. Ob allein der behauptete Wegfall die Erhöhung verursacht, ist nicht geklärt."
  increaseCausedByLoss := .unknown }

private def planOpen : Increase.Facts := { increasedAfter with
  context := ctx "E1935-plan-open" "Die Vergleichsquote nach Wegfall steht wegen unvollständiger Kinderstämme noch nicht fest."
  withLoss := { legalLossPlan with family := { legalLossPlan.family with
    descendants := { legalLossPlan.family.descendants with rootsClosed := .unknown } } } }

private def landDomicile : StateHeir.Facts := {
  context := ctx "E1936-domicile" "Erbberechtigte Verwandte, Ehegatte und Lebenspartner sind ausgeschlossen. Letzter Wohnsitz in Berlin, gewöhnlicher Aufenthalt in Hamburg."
  relativeEntitled := .no
  spouseEntitled := .no
  lifePartnerEntitled := .no
  lastDomicileAtFall := .inLand .berlin
  habitualResidenceAtFall := .inLand .hamburg }

private def landResidence : StateHeir.Facts := { landDomicile with
  context := ctx "E1936-residence" "Der letzte Wohnsitz ist rechtlich nicht feststellbar. Gewöhnlicher Aufenthalt in Hamburg."
  lastDomicileAtFall := .notAscertainable }

private def foreignDomicile : StateHeir.Facts := { landDomicile with
  context := ctx "E1936-foreign-domicile" "Deutsches Erbrecht ist anwendbar. Der feststellbare letzte Wohnsitz lag im Ausland."
  lastDomicileAtFall := .abroad }

private def federalRest : StateHeir.Facts := { landResidence with
  context := ctx "E1936-no-connection" "Der letzte Wohnsitz und der gewöhnliche Aufenthalt sind rechtsförmig als nicht feststellbar beurteilt."
  habitualResidenceAtFall := .notAscertainable }

private def domicileOpen : StateHeir.Facts := { landDomicile with
  context := ctx "E1936-domicile-open" "Letzter Wohnsitz noch nicht rechtlich ermittelt. Gewöhnlicher Aufenthalt in Hamburg ist bereits belegt."
  lastDomicileAtFall := .unknown }

private def privateHeirsOpen : StateHeir.Facts := { landDomicile with
  context := ctx "E1936-heirs-open" "Zuständige Stelle sucht noch nach erbberechtigten Verwandten. Der tatsächliche Ausschluss ist ungeklärt."
  relativeEntitled := .unknown }

private def survivingPartner : StateHeir.Facts := { landDomicile with
  context := ctx "E1936-partner" "Ein erbberechtigter Lebenspartner ist nach vorgelagerter Prüfung vorhanden."
  lifePartnerEntitled := .yes }

private def verifiedFamilyHeirs : StateHeir.Facts := { landDomicile with
  context := ctx "E1936-conflicting-family" "Das behauptete Fehlen privater Erben widerspricht vorhandenen geprüften Quoten im selben Familienfall."
  verifiedFamily := some noLossPlan }

private def willAppointment : Dispositions.Facts := {
  context := ctx "E1937-appoints" "Dokumentiertes Testament, nach Auslegung wird N als Erbe bestimmt. Weitere Wirksamkeits- und Erwerbsvoraussetzungen sind ungeklärt."
  instrumentId := "Testament T"
  declaredAt := 4
  instrument := .testament
  directive := .appointment "N"
  declarationEstablished := .yes
  attributedToDecedent := .yes
  meaningAssessed := .yes }

private def witnessedAppointment : Dispositions.Facts := { willAppointment with
  context := ctx "E1937-effective" "Erbeinsetzung und Erbanfall für N sind nach den weiteren Vorschriften extern positiv festgestellt."
  assessment := { instrumentEffectiveAtFall := .yes, assessmentTime := some 12, heirshipInThisEstate := .yes } }

private def beforeDeath : Dispositions.Facts := { witnessedAppointment with
  context := { (ctx "E1937-before-fall" "Das Testament wird vor dem Erbfall ausgewertet. Für diesen Bezugspunkt ist kein Erbanfall feststellbar.") with
    asOf := 8
    deathEstablished := .no } }

private def bareDisinheritance : Dispositions.Facts := { willAppointment with
  context := ctx "E1938-excludes-relative" "Das Testament enthält die isolierte Anordnung, die Schwester von der gesetzlichen Erbfolge auszuschließen."
  directive := .disinheritance "Schwester" .relative .no }

private def disinheritanceOutsider : Dispositions.Facts := { bareDisinheritance with
  context := ctx "E1938-outsider" "Die bezeichnete Person ist ausdrücklich weder Verwandter noch Ehegatte noch Lebenspartner."
  directive := .disinheritance "Ein Dritter" .other .no }

private def legacy : Dispositions.Facts := { witnessedAppointment with
  context := ctx "E1939-legacy-claim" "Das Testament wendet V eine Geldleistung als Vermögensvorteil zu. Der Leistungsanspruch ist extern festgestellt, eine Übertragung bleibt offen."
  directive := .legacy "V" "Geldleistung G" .yes .no
  assessment := {
    instrumentEffectiveAtFall := .yes
    assessmentTime := some 12
    legacyClaimEstablished := .yes
    legacyClaimAt := some 11 } }

private def legacyTransfer : Dispositions.Facts := { legacy with
  context := ctx "E1939-legacy-transfer" "Der Anspruch ist bei t=11 entstanden. Der vermachte Geldbetrag wurde erst bei t=14 tatsächlich übertragen."
  assessment := { legacy.assessment with
    assessmentTime := some 16
    benefitAlreadyTransferred := .yes
    benefitTransferAt := some 14 } }

private def legacyIsNotAppointment : Dispositions.Facts := { legacy with
  context := ctx "E1939-appointment-in-content" "Die bezeichnete Zuwendung soll die begünstigte Person nach der Fallauslegung durch dieselbe Anordnung als Erben einsetzen."
  directive := .legacy "V" "Geldleistung G" .yes .yes }

private def charge : Dispositions.Facts := { witnessedAppointment with
  context := ctx "E1940-charge" "Der Erbe H erhält die Auflage, die Grabpflege zu übernehmen. Die Leistungspflicht wurde gesondert beurteilt, ein eigenes Leistungsrecht eines Dritten ist nicht zugewendet."
  directive := .charge "H" "Grabpflege" .heir .no
  assessment := {
    instrumentEffectiveAtFall := .yes
    assessmentTime := some 12
    chargeDutyEstablished := .yes
    chargeDutyAt := some 10 } }

private def chargeUnknown : Dispositions.Facts := { charge with
  context := ctx "E1940-claim-open" "Leistungsgebot für den Vermächtnisnehmer V dokumentiert. Ob der Begünstigte ein eigenes Leistungsrecht erhalten sollte, ist ungeklärt."
  directive := .charge "V" "Pflegeleistung" .legatee .unknown }

private def chargeLegatee : Dispositions.Facts := { charge with
  context := ctx "E1940-legatee" "Der Vermächtnisnehmer V soll eine Auflage ohne eigenes Leistungsrecht eines Dritten erfüllen."
  directive := .charge "V" "Pflegeleistung" .legatee .no }

private def contractAppointsCounterparty : Dispositions.Facts := { willAppointment with
  context := ctx "E1941-appointed-counterparty" "Der andere Vertragschließende N wird im Erbvertrag eingesetzt. Weitere Wirksamkeitsprüfung ist offen."
  instrumentId := "Erbvertrag A"
  instrument := .inheritanceContract
  otherContractingParty := some "N" }

private def contractAppointsThird : Dispositions.Facts := { contractAppointsCounterparty with
  context := ctx "E1941-appointed-third" "T ist im Erbvertrag als Dritter eingesetzt. Der andere Vertragspartner ist N."
  directive := .appointment "T" }

private def contractLegacyCounterparty : Dispositions.Facts := { contractAppointsCounterparty with
  context := ctx "E1941-legacy-counterparty" "Das Vermächtnis im Erbvertrag wendet N, dem anderen Vertragschließenden, einen Vermögensvorteil zu."
  directive := .legacy "N" "Buchsammlung" .yes .no }

private def contractLegacyThird : Dispositions.Facts := { contractLegacyCounterparty with
  context := ctx "E1941-legacy-third" "Das Vermächtnis im Erbvertrag wendet den Vermögensvorteil einer dritten Person T zu."
  directive := .legacy "T" "Buchsammlung" .yes .no }

private def contractCharge : Dispositions.Facts := { contractAppointsCounterparty with
  context := ctx "E1941-charge" "Erbvertragliche Auflage an den Erben N. Sie enthält eine Leistungspflicht ohne eigenes Leistungsrecht eines Dritten."
  directive := .charge "N" "Pflegeleistung" .heir .no }

private def contractChoice : Dispositions.Facts := { contractAppointsCounterparty with
  context := ctx "E1941-choice-open" "Die Klausel wählt das Erbrecht des Staats X. Die kollisionsrechtliche Tragfähigkeit ist noch ungeklärt."
  directive := .lawSelection "Erbrecht des Staats X"
  assessment := { instrumentEffectiveAtFall := .yes, assessmentTime := some 14 } }

private def contractChoiceAssessed : Dispositions.Facts := { contractChoice with
  context := ctx "E1941-choice-assessed" "Die bisher offene Rechtswahl ist im synthetischen Fall nach den kollisionsrechtlichen Regeln positiv beurteilt."
  assessment := { contractChoice.assessment with electionEffectiveUnderConflictLaw := .yes } }

private def contractPartyOpen : Dispositions.Facts := { contractAppointsCounterparty with
  context := ctx "E1941-party-open" "Erbvertrag und Einsetzung einer bezeichneten Person sind erfasst. Die Identität der anderen Vertragspartei bleibt offen."
  otherContractingParty := none }

def cases : List PackageCase :=
  [relatedSpouse, onlySpouse, spouseRelationOpen, unrelatedEstate].map DualHeir.Facts.toPackageCase ++
  [increasedAfter, increasedBefore, substituteOnly, causationOpen, planOpen].map Increase.Facts.toPackageCase ++
  [landDomicile, landResidence, foreignDomicile, federalRest, domicileOpen, privateHeirsOpen,
    survivingPartner, verifiedFamilyHeirs].map StateHeir.Facts.toPackageCase ++
  [willAppointment, witnessedAppointment, beforeDeath, bareDisinheritance, disinheritanceOutsider,
    legacy, legacyTransfer, legacyIsNotAppointment, charge, chargeUnknown, chargeLegatee,
    contractAppointsCounterparty, contractAppointsThird, contractLegacyCounterparty, contractLegacyThird,
    contractCharge, contractChoice, contractChoiceAssessed, contractPartyOpen].map Dispositions.Facts.toPackageCase

end Examples

private def supported (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun branch => branch.id == id && branch.supported)

private def refuted (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun branch => branch.id == id && branch.guard.established false)

private def unresolved (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun branch => branch.id == id && !branch.supported && !branch.guard.established false)

private def eventTime (findings : List (Branch String)) (id : String) : Option Tick :=
  (findings.find? (fun b => b.id == id && b.supported)).bind (·.eventAt)

open Examples in
theorem dualBasisChecked :
    relatedSpouse.comparison.map (·.spouseShare) = some (mkRat 1 2) ∧
    relatedSpouse.comparison.map (fun parts => parts.relativesShares.map (·.quota)) = some [mkRat 1 4] ∧
    supported relatedSpouse.findings "spouse-and-relative" = true ∧
    supported relatedSpouse.findings "relative-share-separate" = true ∧
    refuted onlySpouse.findings "spouse-and-relative" = true ∧
    unresolved spouseRelationOpen.findings "spouse-and-relative" = true ∧
    refuted unrelatedEstate.findings "spouse-and-relative" = true := by decide

open Examples in
theorem shareIncreaseChecked :
    increasedAfter.comparison.map (·.increase) = some (mkRat 1 2) ∧
    eventTime increasedAfter.findings "increased-portion-separate" = some 12 ∧
    eventTime increasedBefore.findings "increased-portion-separate" = some 7 ∧
    supported increasedAfter.findings "increased-portion-burden-V-B" = true ∧
    supported increasedAfter.findings "increased-portion-burden-A-A" = true ∧
    refuted increasedAfter.findings "increased-portion-burden-V-C" = true ∧
    supported increasedAfter.findings "increased-portion-equalization" = true ∧
    substituteOnly.comparison.map (·.increase) = some 0 ∧
    refuted substituteOnly.findings "increased-portion-separate" = true ∧
    unresolved causationOpen.findings "increased-portion-separate" = true ∧
    unresolved planOpen.findings "increased-portion-separate" = true := by decide

open Examples in
theorem stateSuccessionChecked :
    landDomicile.result = some (.land .berlin) ∧ landResidence.result = some (.land .hamburg) ∧
    foreignDomicile.result = some .federation ∧ federalRest.result = some .federation ∧
    domicileOpen.result = none ∧ unresolved domicileOpen.findings "state-territory-open" = true ∧
    privateHeirsOpen.result = none ∧ unresolved privateHeirsOpen.findings "land-inherits" = true ∧
    survivingPartner.result = none ∧ refuted survivingPartner.findings "land-inherits" = true ∧
    verifiedFamilyHeirs.result = none := by decide

open Examples in
theorem testamentAndDisinheritanceChecked :
    supported willAppointment.findings "will-appointment" = true ∧
    unresolved willAppointment.findings "effective-heirship-assessment" = true ∧
    supported witnessedAppointment.findings "effective-heirship-assessment" = true ∧
    supported beforeDeath.findings "documented-arrangement" = true ∧
    refuted beforeDeath.findings "effective-heirship-assessment" = true ∧
    supported bareDisinheritance.findings "will-disinheritance" = true ∧
    refuted disinheritanceOutsider.findings "will-disinheritance" = true := by decide

open Examples in
theorem legaciesAndChargesChecked :
    supported legacy.findings "will-legacy" = true ∧
    eventTime legacy.findings "legacy-claim-assessment" = some 11 ∧
    unresolved legacy.findings "legacy-transfer-assessment" = true ∧
    eventTime legacyTransfer.findings "legacy-transfer-assessment" = some 14 ∧
    refuted legacyIsNotAppointment.findings "will-legacy" = true ∧
    supported charge.findings "will-charge" = true ∧
    supported charge.findings "charge-no-direct-claim" = true ∧
    supported chargeLegatee.findings "will-charge" = true ∧
    unresolved chargeUnknown.findings "will-charge" = true := by decide

open Examples in
theorem inheritanceContractChecked :
    supported contractAppointsCounterparty.findings "contract-appointment" = true ∧
    supported contractAppointsCounterparty.findings "beneficiary-other-party" = true ∧
    supported contractAppointsThird.findings "beneficiary-third-party" = true ∧
    supported contractLegacyCounterparty.findings "beneficiary-other-party" = true ∧
    supported contractLegacyThird.findings "contract-legacy" = true ∧
    supported contractLegacyThird.findings "beneficiary-third-party" = true ∧
    supported contractCharge.findings "contract-charge" = true ∧
    supported contractChoice.findings "contract-law-choice" = true ∧
    unresolved contractChoice.findings "choice-applicable-assessment" = true ∧
    supported contractChoiceAssessed.findings "choice-applicable-assessment" = true ∧
    unresolved contractPartyOpen.findings "beneficiary-other-party" = true := by decide

def package : Package := ⟨"succession-arrangements",
  "Erbteilserhöhung, Staatserbfolge und Verfügungen von Todes wegen", Examples.cases⟩

end GermanLegalLean.BGB.SuccessionArrangements
