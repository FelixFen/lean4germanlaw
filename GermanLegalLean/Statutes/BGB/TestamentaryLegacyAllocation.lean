import GermanLegalLean.Statutes.BGB.TestamentaryDesignations
import GermanLegalLean.Statutes.BGB.SuccessionArrangements
import GermanLegalLean.Statutes.BGB.Receipt
import GermanLegalLean.Statutes.BGB.MultipleCreditorsAndIndivisiblePerformance

namespace GermanLegalLean.BGB.TestamentaryLegacyAllocation

open InheritanceAcceptance (Observed)
open TestamentaryDesignations (Gift)
open Std.Internal (Rat mkRat)

private def chargeId := "bgb.2147.1.eligible-legacy-burden"
private def defaultChargeId := "bgb.2147.2.heir-burden-in-absence-of-different-direction"
private def heirRatioId := "bgb.2148.1.allocation-by-shares-of-burdened-heirs"
private def legacyRatioId := "bgb.2148.1.allocation-by-values-of-burdened-legatees"
private def excludedItemId := "bgb.2149.1.excluded-estate-item-deemed-legacy-to-statutory-heirs"
private def fiscusId := "bgb.2149.2.fiscus-outside-statutory-heirs-for-excluded-item"
private def advanceId := "bgb.2150.1.advance-legacy-preserved-where-recipient-is-burdened"
private def poolId := "bgb.2151.1.1.selection-from-designated-legatees"
private def bearerDeclarationId := "bgb.2151.2.1.burdened-person-declares-to-selected-legatee"
private def thirdDeclarationId := "bgb.2151.2.1.third-person-declares-to-burdened-person"
private def inabilityId := "bgb.2151.3.1.joint-creditors-when-designated-decider-cannot-determine"
private def deadlineId := "bgb.2151.3.2.joint-creditors-on-expiry-of-court-deadline"
private def noDivisionId := "bgb.2151.3.3.actual-recipient-not-bound-to-divide-in-doubt"
private def alternativeId := "bgb.2152.1.alternative-legatees-presumed-to-be-chosen-by-burdened-person"
private def legacyRef := "bgb.1939.1.legacy"
private def thirdChoiceRef := "bgb.2065.2.1.third-party-cannot-determine-recipient"
private def firstOrderRef := "bgb.1924.1.1.descendants"
private def fiscalLandRef := "bgb.1936.1.land-and-residence"
private def fiscalFederalRef := "bgb.1936.2.federal-residual-heir"
private def receiptRef := "bgb.130.1.1.absence-and-receipt"
private def creditorRef := MultipleCreditorsAndIndivisiblePerformance.choiceSource

private def fact (label : String) (e : Evidence) (refs : List String) : Guard := .fact label e refs

private def gap (label : String) (refs : List String) (e : Evidence := .unknown) : Guard :=
  fact label (if e == .disputed then .disputed else .unknown) refs

private def excludesIfKnown (g : Guard) (label : String) (refs : List String) : Guard :=
  if g.established then .deny g
  else gap label refs (if g.gaps.any (·.evidence == .disputed) then .disputed else .unknown)

private def emit (id subject outcome : String) (refs : List String) (g : Guard)
    (t : Option Tick := none) : Branch String :=
  ⟨id, refs, subject, outcome, g, if g.established then t else none⟩

private def roster (people : List String) (minimum : Nat) (refs : List String) : Guard := .all [
  .check "Mindestzahl unterscheidbarer, bezeichneter Personen" (minimum ≤ people.eraseDups.length &&
    people.all (!·.isEmpty)),
  if people.eraseDups.length == people.length then .top else
    fact "Ein Personenkennzeichen wird in der maßgeblichen Liste mehrfach geführt" .disputed refs]

structure ScopeKey where
  caseId : String
  estate : String
  testator : String
  will : String
  clause : String
  benefit : String
  extent : String
  fall : Tick
  deriving BEq, Repr

structure Scope where
  gift : Gift
  benefit : String
  extent : String
  sameBenefitAndExtent : Evidence := .unknown
  deriving Repr

def Scope.key (s : Scope) : ScopeKey :=
  ⟨s.gift.will.review.caseId, s.gift.estate, s.gift.will.testator, s.gift.will.id, s.gift.clause,
    s.benefit, s.extent, s.gift.deathAt⟩

def Scope.asOf (s : Scope) : Tick := s.gift.will.review.asOf

def Scope.subject (s : Scope) : String := s.gift.clause ++ " · " ++ s.benefit ++ " · " ++ s.extent

def Scope.guard (s : Scope) (refs : List String) : Guard := .all [
  s.gift.guard refs, .check "Zuwendung und geprüfter Ausschnitt sind bezeichnet"
    (!s.benefit.isEmpty && !s.extent.isEmpty),
  fact "Gegenstand oder Leistung wurde dieser Klausel und diesem Ausschnitt rechtlich zugeordnet"
    s.sameBenefitAndExtent refs]

/-- Die qualifizierte Zuwendung ist als Eingabe belegt. Anspruchserwerb, Erfüllung
    und Rechtsfragen des jeweils untersuchten Sondertatbestands sind hiervon getrennt. -/
structure Legacy where
  scope : Scope
  testamentaryBenefitInScope : Evidence := .unknown
  deriving Repr

def Legacy.guard (l : Legacy) (refs : List String) : Guard := .all [
  l.scope.guard refs,
  fact "Rechtlich festgestellte testamentarische Zuwendung als Vermächtnisgrundlage im geprüften Umfang"
    l.testamentaryBenefitInScope (legacyRef :: refs)]

namespace Burden

inductive Role where
  | heir | legatee | other | unknown | disputed
  deriving BEq, Repr

structure RoleAt where
  key : ScopeKey
  person : String
  role : Role
  time : Tick
  verified : Evidence := .unknown
  deriving Repr

def RoleAt.isRole (r : RoleAt) (s : Scope) (who : String) (atTime : Tick) (role : Role)
    (refs : List String) : Guard :=
  if r.key != s.key || r.person != who || r.time != atTime then
    gap "Rechtsstellung betrifft dieselbe Person und Zuwendung zur maßgeblichen Zeit" refs
  else .all [
    fact s!"Erben- oder Vermächtnisnehmerstellung von {who} bei t={atTime} ist rechtlich festgestellt" r.verified refs,
    match r.role with
    | .unknown => gap "Rechtliche Rolle der bezeichneten Person ist bestimmt" refs
    | .disputed => fact "Rechtliche Rolle der bezeichneten Person ist streitig" .disputed refs
    | v => .check "Die tatsächlich festgestellte Rechtsstellung entspricht dem Tatbestand" (v == role)]

structure DirectionCheck where
  key : ScopeKey
  instruction : String
  legalInterpretation : Evidence := .unknown
  deriving Repr

inductive Direction where
  | appoints (record : DirectionCheck) (person : String)
  | otherwise (record : DirectionCheck)
  | noOtherInstruction (record : DirectionCheck)
  | unclear | disputed
  deriving Repr

structure Facts where
  legacy : Legacy
  holder : String
  roleAtIssue : RoleAt
  direction : Direction := .unclear
  deriving Repr

def Facts.context (f : Facts) (refs : List String) : Guard := .all [
  f.legacy.guard refs, .check "Die auf Beschwer zu prüfende Person ist bezeichnet" !f.holder.isEmpty]

def Facts.role (f : Facts) (r : Role) (refs : List String) : Guard :=
  f.roleAtIssue.isRole f.legacy.scope f.holder f.legacy.scope.asOf r refs

def Facts.directionCheck (f : Facts) (d : DirectionCheck) (refs : List String) : Guard :=
  if d.key != f.legacy.scope.key then gap "Auslegungsbefund ist genau dieser Zuwendung und dem Ausschnitt zugeordnet" refs
  else .all [.check "Ausgelegte Anordnung oder vollständige Prüfung ist bezeichnet" !d.instruction.isEmpty,
    fact "Erblasserbestimmung im bezeichneten Ausschnitt ist rechtlich und tatsächlich geklärt"
      d.legalInterpretation refs]

def Facts.express (f : Facts) : Guard := .all [f.context [chargeId],
  .any [f.role .heir [chargeId], f.role .legatee [chargeId]],
  match f.direction with
  | .appoints d named => .all [f.directionCheck d [chargeId],
      .check "Diese Person ist als Beschwerte bestimmt" (named == f.holder)]
  | .otherwise d | .noOtherInstruction d => excludesIfKnown (f.directionCheck d [chargeId])
      "Auslegung widerlegt oder bestätigt die konkrete ausdrückliche Zuordnung" [chargeId]
  | .unclear => gap "Ausdrückliche Beschwer dieser Person und ihr sachlicher Umfang sind geklärt" [chargeId]
  | .disputed => fact "Ausdrückliche Beschwer ist streitig" .disputed [chargeId]]

def Facts.defaultHeir (f : Facts) : Guard := .all [f.context [defaultChargeId], f.role .heir [defaultChargeId],
  match f.direction with
  | .noOtherInstruction d => f.directionCheck d [defaultChargeId]
  | .appoints d _ | .otherwise d => excludesIfKnown (f.directionCheck d [defaultChargeId])
      "Abweichende Zuordnung ist rechtlich geklärt" [defaultChargeId]
  | .unclear => gap "Abweichende Anordnung für denselben Umfang ist durch vollständige Auslegung geklärt" [defaultChargeId]
  | .disputed => fact "Abweichende Zuordnung durch den Erblasser ist streitig" .disputed [defaultChargeId]]

def Facts.burdened (f : Facts) : Guard := .any [f.express, f.defaultHeir]

def Facts.findings (f : Facts) : List (Branch String) :=
  let subject := f.legacy.scope.subject ++ " · " ++ f.holder
  [emit "2147-expressly-burdened-heir-or-legatee" subject
    "Die festgestellte Erblasseranordnung belastet diese Person im bezeichneten Umfang mit dem Vermächtnis."
    [chargeId, legacyRef] f.express,
   emit "2147-heir-bears-legacy-under-statutory-default" subject
    "Die bezeichnete Erbenstellung trägt die Beschwer in diesem Umfang aufgrund der gesetzlichen Auffangregel."
    [defaultChargeId, legacyRef] f.defaultHeir]

end Burden

namespace Allocation

inductive Base where
  | heirShare (share : Rat)
  | benefitsValue (amount : Nat) (valuationBasis : String)
  | unclear | disputed
  deriving Repr

structure Entry where
  burden : Burden.Facts
  base : Base
  verifiedInThisScope : Evidence := .unknown
  deriving Repr

inductive Kind where
  | amongHeirs | amongLegatees
  deriving BEq, Repr

def Kind.ref : Kind → String
  | .amongHeirs => heirRatioId
  | .amongLegatees => legacyRatioId

def Kind.role : Kind → Burden.Role
  | .amongHeirs => .heir
  | .amongLegatees => .legatee

def Entry.weight (e : Entry) (kind : Kind) (commonValuation : String) : Option Rat :=
  match kind, e.base with
  | .amongHeirs, .heirShare quota => if 0 < quota && quota ≤ 1 then some quota else none
  | .amongLegatees, .benefitsValue amount basis =>
    if 0 < amount && !basis.isEmpty && basis == commonValuation then some (mkRat (Int.ofNat amount) 1) else none
  | _, _ => none

def Entry.commonBurden (e : Entry) (l : Legacy) (kind : Kind) : Guard :=
  let refs := [kind.ref]
  if e.burden.legacy.scope.key != l.scope.key || e.burden.legacy.scope.asOf != l.scope.asOf then
    gap "Grundlage der Teilbelastung gehört zum selben Vermächtnis und derselben Bewertung" refs
  else .all [e.burden.burdened, e.burden.role kind.role refs]

def Entry.checkedWeight (e : Entry) (kind : Kind) (valuation : String) : Guard :=
  let refs := [kind.ref]
  .all [fact s!"Geprüfte Erbquote oder Wertfeststellung zur Beschwer von {e.burden.holder}" e.verifiedInThisScope refs,
    match e.base with
    | .unclear => gap "Wert oder Quote ist bestimmt" refs
    | .disputed => fact "Wert oder Quote ist streitig" .disputed refs
    | _ => .check "Quote oder Wert ist positiv und stammt aus der einheitlichen Bemessungsgrundlage"
        (e.weight kind valuation).isSome]

structure Facts where
  legacy : Legacy
  kind : Kind
  entries : List Entry
  allBurdenedInThisExtent : Evidence := .unknown
  uniformValuation : String := ""
  otherDirection : Evidence := .unknown
  deriving Repr

def Facts.totalWeight (f : Facts) : Rat :=
  (f.entries.filterMap (·.weight f.kind f.uniformValuation)).foldl (· + ·) 0

def Facts.statute (f : Facts) : Guard :=
  let refs := [f.kind.ref]
  .all [f.legacy.guard refs, f.legacy.scope.gift.inDoubt refs,
    .deny (fact "Abweichender Verteilungsschlüssel des Erblassers ist festgestellt" f.otherDirection refs),
    if f.allBurdenedInThisExtent == .yes then
      roster (f.entries.map (·.burden.holder)) 2 refs
    else gap "Vollständiger Kreis aller in demselben Umfang Belasteten ist festgestellt" refs f.allBurdenedInThisExtent,
    .all (f.entries.map (·.commonBurden f.legacy f.kind))]

def Facts.computableShares (f : Facts) : Guard :=
  .all [f.statute, .all (f.entries.map (·.checkedWeight f.kind f.uniformValuation)),
    match f.kind with
    | .amongHeirs => if f.totalWeight ≤ 1 then .top else
        fact "Erbquoten der Belasteten überschreiten den vollständigen Nachlass" .disputed [f.kind.ref]
    | .amongLegatees => .top]

def Facts.shares (f : Facts) : Option (List (String × Rat)) :=
  if f.computableShares.established then
    let total := f.totalWeight
    some (f.entries.filterMap fun e =>
      (e.weight f.kind f.uniformValuation).map fun weight => (e.burden.holder, weight / total))
  else none

def Facts.findings (f : Facts) : List (Branch String) :=
  let refs := [f.kind.ref, chargeId, defaultChargeId]
  [emit "2148-default-allocation-among-homogeneous-group" f.legacy.scope.subject
    "Im ausgewiesenen Personenkreis gilt die anteilige Beschwer nach den gesetzlich maßgeblichen Gewichten."
    refs f.statute,
   emit "2148-exact-numeric-allocation-is-established" f.legacy.scope.subject
    "Die Werte oder Erbquoten reichen zur Berechnung der einzelnen Belastungsanteile aus."
    refs f.computableShares] ++
  (f.shares.getD []).map fun (holder, quota) =>
    emit "2148-normalized-share-of-common-burden" (f.legacy.scope.subject ++ " · " ++ holder)
      s!"Anteil an genau dieser Beschwer innerhalb der festgestellten Gruppe: {quota}."
      refs f.computableShares

end Allocation

namespace ExcludedThing

inductive HeirKind where
  | privateHeir | fiscus
  deriving BEq, Repr

structure StatutoryHeir where
  person : String
  kind : HeirKind
  verified : Evidence := .unknown
  deriving Repr

structure Snapshot where
  key : ScopeKey
  evaluatedAt : Tick
  members : List StatutoryHeir
  hypotheticalStatutorySuccessionAtFall : Evidence := .unknown
  closed : Evidence := .unknown
  deriving Repr

inductive Record where
  | certified (snapshot : Snapshot)
  | computedFamily (key : ScopeKey) (family : IntestateSuccession.Facts)
      (usedAsHypotheticalStatutorySuccession : Evidence)
  | computedState (key : ScopeKey) (state : SuccessionArrangements.StateHeir.Facts)
      (usedAsHypotheticalStatutorySuccession : Evidence)
  | unclear | disputed
  deriving Repr

structure Facts where
  scope : Scope
  institutedHeir : String
  heirAtFall : Burden.RoleAt
  belongsToEstateAtFall : Evidence := .unknown
  appointedByOperativeTestament : Evidence := .unknown
  testamentActuallyKeepsItemFromThisHeir : Evidence := .unknown
  statutory : Record := .unclear
  deriving Repr

def Facts.interpretation (f : Facts) : Guard := .all [
  f.scope.guard [excludedItemId],
  .check "Eingesetzter Erbe, dem der Gegenstand vorenthalten wird, ist bezeichnet" !f.institutedHeir.isEmpty,
  f.heirAtFall.isRole f.scope f.institutedHeir f.scope.key.fall .heir [excludedItemId],
  fact "Erbenstellung beruht in diesem Sachverhalt auf testamentarischer Einsetzung"
    f.appointedByOperativeTestament [excludedItemId],
  fact "Die Verfügung nimmt dem eingesetzten Erben gerade den bezeichneten Nachlassgegenstand"
    f.testamentActuallyKeepsItemFromThisHeir [excludedItemId],
  fact "Der bezeichnete Gegenstand gehört beim ursprünglichen Erbfall zum Nachlass"
    f.belongsToEstateAtFall [excludedItemId]]

def Facts.namedRole (f : Facts) (person : String) (kind : HeirKind) : Guard :=
  let s := f.scope
  let refs := [excludedItemId, fiscusId, firstOrderRef, fiscalLandRef, fiscalFederalRef]
  match f.statutory with
  | .certified record =>
    if record.key != s.key || record.evaluatedAt != s.asOf then
      gap "Die geprüfte gesetzliche Erbfolge gehört zu diesem Erbfall und Ausschnitt" refs
    else
      let names := record.members.map (·.person)
      let selected := record.members.find? (·.person == person)
      .all [fact "Der Erbkreis wurde nach gesetzlicher Erbfolge auf den tatsächlichen Erbfall bezogen geprüft"
          record.hypotheticalStatutorySuccessionAtFall refs, roster names 0 refs,
        match selected with
        | some row => .all [fact "Die bezeichnete Person ist in der geprüften gesetzlichen Stellung festgestellt"
            row.verified refs, .check "Gesetzliche Erbenstellung besitzt den für diese Aussage erforderlichen Typ"
              (row.kind == kind)]
        | none => fact "Die Person gehört zur gesetzlich berufenen Gruppe"
            (absentEvidence record.closed) refs]
  | .computedFamily key family certified =>
    let c := family.context
    if key != s.key || c.id != s.key.caseId || c.decedent != s.key.testator || c.estate != s.key.estate ||
        c.fallAt != s.key.fall || c.asOf != s.asOf then
      gap "Familienberechnung betrifft genau denselben Erblasser und Zeitpunkt des Erbfalls" refs
    else .all [
      fact "Familienverteilung ist allein als gesetzliche Vergleichsfolge für die Klausel angesetzt" certified refs,
      match family.shares with
      | some shares => .check "Person ist in der abgeschlossenen gesetzlichen Privatverteilung genannt"
          (kind == .privateHeir && shares.any (·.person == person))
      | none => gap "Die anhand der Familienakte nötige gesetzliche Verteilung ist vollständig bestimmt" refs]
  | .computedState key state certified =>
    let c := state.context
    if key != s.key || c.id != s.key.caseId || c.decedent != s.key.testator || c.estate != s.key.estate ||
        c.fallAt != s.key.fall || c.asOf != s.asOf then
      gap "Vergleichsakte für den Fiskus betrifft genau diesen Erbfall und Ausschnitt" refs
    else .all [
      fact "Staatserbfolge wird allein als gesetzliche Vergleichsfolge untersucht" certified refs,
      match state.result with
      | some (.land land) => .check "Staatserbenstellung gehört im Vergleich dem bestimmten Land"
          (kind == .fiscus && person == land.label)
      | some .federation => .check "Staatserbenstellung gehört im Vergleich dem Bund"
          (kind == .fiscus && person == "Bund")
      | none => gap "Staatserbfolge ist für diesen Erbfall nach ihren eigenen Voraussetzungen festgestellt" refs]
  | .unclear => gap "Gesetzliche Erbenstellung beim ursprünglichen Erbfall ist für diese Person geprüft" refs
  | .disputed => fact "Maßgebliche gesetzliche Erbenstellung ist streitig" .disputed refs

def Facts.bequeathedTo (f : Facts) (person : String) : Guard :=
  .all [f.interpretation, .check "Begünstigte Person ist bezeichnet" !person.isEmpty, f.namedRole person .privateHeir]

def Facts.fiscExcluded (f : Facts) (person : String) : Guard :=
  .all [f.interpretation, f.namedRole person .fiscus]

structure Recognition where
  legacy : Legacy
  beneficiary : String
  deriving Repr

def Facts.recognize? (f : Facts) (person : String) : Option Recognition :=
  if (f.bequeathedTo person).established then some ⟨⟨f.scope, .yes⟩, person⟩ else none

def Facts.findings (f : Facts) (person : String) : List (Branch String) :=
  let subject := f.scope.subject ++ " · " ++ person
  [emit "2149-excluded-estate-item-is-deemed-bequeathed-to-proved-private-statutory-heir"
    subject "Der ausgeschlossene Nachlassgegenstand gilt für die bezeichnete Person aus dem gesetzlichen Erbkreis als vermacht."
    [excludedItemId, fiscusId, firstOrderRef, fiscalLandRef, fiscalFederalRef] (f.bequeathedTo person) (some f.scope.key.fall),
   emit "2149-fiscus-excluded-from-statutory-beneficiaries" subject
    "Der als gesetzlicher Staatserbe ermittelte Fiskus bleibt von dem Vermächtnis nach § 2149 ausgeschlossen."
    [fiscusId, fiscalLandRef, fiscalFederalRef] (f.fiscExcluded person) (some f.scope.key.fall)]

end ExcludedThing

namespace AdvanceLegacy

structure Facts where
  burden : Burden.Facts
  heirRecipient : String
  heirAtAssessment : Burden.RoleAt
  testamentaryBenefitToThisHeir : Evidence := .unknown
  deriving Repr

def Facts.legacyDespiteSelfBurden (f : Facts) : Guard :=
  let s := f.burden.legacy.scope
  .all [f.burden.burdened, .check "Bedachter Erbe und konkret Beschwerter sind dieselbe Person"
      (!f.heirRecipient.isEmpty && f.heirRecipient == f.burden.holder),
    f.heirAtAssessment.isRole s f.heirRecipient s.asOf .heir [advanceId],
    fact "Die Zuwendung ist dem bezeichneten Erben als Vorausvermächtnis im betroffenen Umfang zugeordnet"
      f.testamentaryBenefitToThisHeir [advanceId, legacyRef]]

def Facts.findings (f : Facts) : List (Branch String) :=
  [emit "2150-legacy-character-preserved-despite-beneficiarys-own-burden"
    (f.burden.legacy.scope.subject ++ " · " ++ f.heirRecipient)
    "Die Zuwendung gilt auch im Ausschnitt der eigenen Beschwer des bedachten Erben als Vermächtnis."
    [advanceId, legacyRef, chargeId, defaultChargeId] f.legacyDespiteSelfBurden]

end AdvanceLegacy

namespace Selection

inductive Actor where
  | bearer
  | third (person : String)
  deriving BEq, Repr

inductive Mandate where
  | express (record : Burden.DirectionCheck) (actor : Actor)
  | noDifferentDesignation (record : Burden.DirectionCheck)
  | excluded (record : Burden.DirectionCheck)
  | unclear | disputed
  deriving Repr

structure Nomination where
  burden : Burden.Facts
  candidates : List String
  listDefinedByTestator : Evidence := .unknown
  exactlyOneOfThemInAlternative : Evidence := .unknown
  mandate : Mandate := .unclear
  deriving Repr

def Nomination.scope (f : Nomination) : Scope := f.burden.legacy.scope

def Nomination.population (f : Nomination) : Guard := .all [
  f.burden.burdened, roster f.candidates 2 [poolId],
  fact "Der Erblasser hat den vollständigen Kreis der für dieses eine Vermächtnis Bedachten selbst festgelegt"
    f.listDefinedByTestator [poolId, alternativeId]]

def Nomination.who (f : Nomination) : Actor → String
  | .bearer => f.burden.holder
  | .third person => person

def Nomination.explicit (f : Nomination) : Guard := .all [f.population, match f.mandate with
  | .express record actor => .all [f.burden.directionCheck record [poolId], match actor with
    | .bearer => .top
    | .third person => .check "Der bestimmte Dritte unterscheidet sich vom Erblasser und vom Beschwerten"
        (!person.isEmpty && person != f.scope.key.testator && person != f.burden.holder)]
  | .noDifferentDesignation record | .excluded record =>
    excludesIfKnown (f.burden.directionCheck record [poolId]) "Ausdrückliche Auswahlzuweisung ist geprüft" [poolId]
  | .unclear => gap "Die ausdrückliche Auswahlzuweisung durch den Erblasser ist festgestellt" [poolId]
  | .disputed => fact "Ausdrückliche Auswahlzuweisung ist streitig" .disputed [poolId]]

def Nomination.alternative (f : Nomination) : Guard := .all [f.population,
  fact "Der Erblasser hat genau einen aus dem bezeichneten Kreis alternativ bedacht"
    f.exactlyOneOfThemInAlternative [alternativeId],
  match f.mandate with
  | .noDifferentDesignation record => f.burden.directionCheck record [alternativeId]
  | .express record _ | .excluded record => excludesIfKnown (f.burden.directionCheck record [alternativeId])
      "Abweichende Erblasserbestimmung ist für diese Alternative geklärt" [alternativeId]
  | .unclear => gap "Die Verfügung ist auf eine vorrangige Auswahlzuweisung ausgelegt worden" [alternativeId]
  | .disputed => fact "Von der Zweifelsregel abweichende Zuordnung ist streitig" .disputed [alternativeId]]

def Nomination.actor (f : Nomination) : Option Actor :=
  match f.mandate with
  | .express _ actor => some actor
  | .noDifferentDesignation _ => some .bearer
  | _ => none

def Nomination.authority (f : Nomination) : Guard := .any [f.explicit, f.alternative]

def Nomination.assignedTo (f : Nomination) (who : String) : Guard := .all [
  f.authority,
  match f.actor with
  | some actor => .check "Die rechtlich bezeichnete Auswahlperson ist dieselbe" (f.who actor == who)
  | none => gap "Für das konkrete Vermächtnis ist die Auswahlperson bestimmt" [poolId, alternativeId]]

/-- Der belegte Auswahlkreis begrenzt hier eine konkrete Befugnis im Sinne des § 2065 Abs. 2. -/
def Nomination.delegation? (f : Nomination) : Option TestamentaryDesignations.Entrustment.Facts :=
  if !f.explicit.established then none
  else
    match f.actor with
    | some (.third who) =>
      let gift := f.scope.gift
      some {
        will := gift.will
        clause := gift.clause
        thirdParty := who
        decision := .recipient
        benefitKind := .legacy
        mandateActuallyConveysChoice := .yes
        authority := some ⟨gift.will.id, gift.clause, who, .selectNamedLegatee f.candidates, .yes⟩ }
    | _ => none

def Nomination.addressee (f : Nomination) (candidate : String) : Option String :=
  f.actor.map fun kind =>
    match kind with
    | .bearer => candidate
    | .third _ => f.burden.holder

inductive ReceiptProof where
  | checked (declaration addressee : String) (stamp : Stamp)
  | calculated (case : Receipt.Case)
  | expresslyIneffective (legalFinding : Evidence)
  | unclear | disputed
  deriving Repr

structure DeadlineTiming where
  order : String
  firstExcluded : Tick
  legalOccurrence : Tick
  timeSatisfiesSpecificOrder : Evidence := .unknown
  deriving Repr

structure Action where
  key : ScopeKey
  id : String
  chooser : String
  selected : String
  addressee : String
  declared : Observed := {}
  expresslyChoosesPersonForLegacy : Evidence := .unknown
  authorityAtDeclaration : Evidence := .unknown
  receipt : ReceiptProof := .unclear
  timing : Option DeadlineTiming := none
  deriving Repr

def Action.refs (f : Nomination) : List String :=
  match f.actor with
  | some .bearer => [bearerDeclarationId, receiptRef]
  | some (.third _) => [thirdDeclarationId, receiptRef]
  | none => [bearerDeclarationId, thirdDeclarationId, receiptRef]

def Action.stamp (a : Action) (f : Nomination) : Option Stamp :=
  match a.receipt with
  | .checked id who s => if id == a.id && who == a.addressee then some s else none
  | .calculated c =>
    if c.id == f.scope.key.caseId && c.asOf == f.scope.asOf && some c.madeAt == a.declared.time then
      c.toStamp? a.id a.addressee
    else none
  | _ => none

def Action.selectionAct (a : Action) (f : Nomination) : Guard :=
  let refs := Action.refs f
  if a.key != f.scope.key then .bottom
  else .all [f.assignedTo a.chooser,
    .check "Erklärung und ausgewählte Person sind eindeutig bezeichnet"
      (!a.id.isEmpty && f.candidates.contains a.selected),
    .check "Erklärung richtet sich an den gesetzlich maßgeblichen Empfänger"
      (!a.addressee.isEmpty && f.addressee a.selected == some a.addressee),
    a.declared.byTime s!"Auswahlerklärung {a.id} von {a.chooser} gegenüber {a.addressee}" f.scope.asOf refs,
    match a.declared.time with
    | some date => .check "Auswahlerklärung liegt am ursprünglichen Erbfall oder danach" (f.scope.key.fall ≤ date)
    | none => gap "Abgabezeit der Auswahlerklärung ist festgestellt" refs,
    fact "Die Erklärung bestimmt gerade diese Person für das geprüfte Vermächtnis"
      a.expresslyChoosesPersonForLegacy refs,
    fact "Die konkrete Auswahlbefugnis bestand bei Abgabe dieser Erklärung" a.authorityAtDeclaration refs]

def Action.effective (a : Action) (f : Nomination) : Guard :=
  let refs := Action.refs f
  .all [a.selectionAct f,
    match a.stamp f with
    | some s => .all [.check "Abgabezeit des Zugangsbelegs gehört zu der ausgewiesenen Erklärung"
        (some s.madeAt == a.declared.time),
        s.guard ("Auswahlerklärung " ++ a.id) f.scope.asOf]
    | none => match a.receipt with
      | .expresslyIneffective finding =>
        .deny (fact "Rechtliche Unwirksamkeit gegenüber dem bezeichneten Empfänger ist geprüft und belegt" finding refs)
      | .disputed => fact "Zugang oder Wirksamkeit gegenüber dem maßgeblichen Adressaten ist streitig" .disputed refs
      | _ => gap "Rechtlich wirksamer Zugang der Auswahl an diesem Empfänger ist für genau diese Erklärung festgestellt" refs]

private def earlyMark (time : Option Tick) (cutoff : Tick) (refs : List String) : Guard :=
  match time with
  | some t => if t == cutoff then gap "Reihenfolge der rechtlich gesonderten Ereignisse an gemeinsamer Zeitmarke ist geklärt" refs
      else .check s!"Ereigniszeit t={t} vor Vergleichszeit t={cutoff}" (t < cutoff)
  | none => gap "Maßgebliche Ereigniszeit für den Vergleich ist festgestellt" refs

def Action.potentiallyEffectiveAfterReceiving (a : Action) (f : Nomination) : Guard :=
  match a.stamp f with
  | some s =>
    if f.scope.asOf < s.time then
      .all [a.selectionAct f, gap "Vor dem Stichtag abgegebene Erklärung könnte noch wirksam werden" (Action.refs f)]
    else a.effective f
  | none => a.effective f

def Action.competesWithInability (a : Action) (f : Nomination) (t : Tick) : Guard :=
  .all [a.potentiallyEffectiveAfterReceiving f, earlyMark a.declared.time t [inabilityId, receiptRef]]

/-- Das Datum der fristwahrenden Erklärung wird getrennt vom Wirksamwerden geführt.
    Wenn sowohl Abgabe als auch Zugang vor der ersten ausgeschlossenen Zeitmarke
    liegen, ist die Reihenfolge für diesen Modellpfad bereits eindeutig. -/
def Action.timely (a : Action) (f : Nomination) (order : String) (firstExcluded : Tick) : Guard :=
  let refs := [deadlineId, receiptRef]
  .all [a.potentiallyEffectiveAfterReceiving f,
    match a.declared.time with
    | some dispatch =>
      if firstExcluded ≤ dispatch then .check s!"Abgabe bei t={dispatch} vor dem ersten ausgeschlossenen Zeitpunkt t={firstExcluded}" false
      else
        match a.timing with
        | some t =>
          if t.order != order || t.firstExcluded != firstExcluded then gap "Fristbefund zu dieser konkreten Auswahlerklärung und gerichtlichen Frist ist zugeordnet" refs
          else .all [fact "Rechtlich maßgeblicher Zeitpunkt zur Wahrung dieser konkreten gerichtlichen Frist"
                t.timeSatisfiesSpecificOrder refs,
              match a.stamp f with
              | some s => .check "Rechtlich geprüfte Fristmarke liegt zwischen Abgabe und wirksamem Zugang"
                  (dispatch ≤ t.legalOccurrence && t.legalOccurrence ≤ s.time)
              | none => gap "Ende des zeitlichen Bereichs für diese Erklärung ist festgestellt" refs,
              .check s!"Maßgebliche Erklärungszeit t={t.legalOccurrence} vor der ersten ausgeschlossenen Marke t={firstExcluded}"
                (t.legalOccurrence < firstExcluded)]
        | none =>
          match a.stamp f with
          | some s => if s.time < firstExcluded then .check "Abgabe und wirksamer Zugang liegen vor der ersten ausgeschlossenen Marke" true
              else gap "Ob Abgabe oder späterer Zugang die Frist wahrt, ist für die konkrete Frist rechtlich geprüft" refs
          | none => gap "Wirksame Erklärung und fristwahrender Zeitpunkt sind bestimmt" refs
    | none => gap "Abgabezeit für diese gerichtliche Frist ist festgestellt" refs]

structure HistoricalReview where
  key : ScopeKey
  chooser : String
  through : Tick
  complete : Evidence := .unknown
  deriving Repr

def HistoricalReview.closed (r : HistoricalReview) (f : Nomination) (atTime : Tick) (refs : List String) : Guard :=
  if r.key != f.scope.key || f.actor.map f.who != some r.chooser || r.through < atTime ||
      f.scope.asOf < r.through then
    gap "Erklärungs- oder Verfahrensakte deckt dieselbe Auswahlperson, Zuwendung und den maßgeblichen Zeitraum ab" refs
  else if r.complete == .yes then
    fact "Die zugehörige Akte ist bis zur geprüften Zeit vollständig" .yes refs
  else gap "Die zugehörige Akte ist bis zur geprüften Zeit vollständig" refs r.complete

structure Inability where
  key : ScopeKey
  chooser : String
  event : String
  inability : Observed := {}
  actuallyCannotDecide : Evidence := .unknown
  firstRelevantInabilityInHistory : Evidence := .unknown
  deriving Repr

def Inability.guard (e : Inability) (f : Nomination) : Guard :=
  let refs := [inabilityId]
  if e.key != f.scope.key then gap "Unvermögen betrifft diese Auswahlaufgabe und Person" refs
  else .all [f.assignedTo e.chooser,
    .check "Ereignis des Unvermögens ist bezeichnet" !e.event.isEmpty,
    e.inability.byTime "Zeitlich festgestelltes Unvermögen zur Entscheidung" f.scope.asOf refs,
    match e.inability.time with
    | some t => .check "Unvermögen besteht ab Erbfall innerhalb der geprüften Aufgabe" (f.scope.key.fall ≤ t)
    | none => gap "Zeitpunkt des Unvermögens ist festgestellt" refs,
    fact "Beschwerter oder Dritter kann die Auswahl rechtlich oder tatsächlich nicht treffen"
      e.actuallyCannotDecide refs,
    if e.firstRelevantInabilityInHistory == .yes then
      fact "Der Befund erfasst das erste rechtlich relevante Unvermögen" .yes refs
    else gap "Der Befund erfasst das erste rechtlich relevante Unvermögen" refs e.firstRelevantInabilityInHistory]

structure Deadline where
  key : ScopeKey
  chooser : String
  court : String
  application : String
  applicant : String
  request : Observed := {}
  standingAndApplicationLegallyQualified : Evidence := .unknown
  order : String
  issued : Observed := {}
  properlyNotified : Observed := {}
  probateOrderSetsDeadlineForThisChooser : Evidence := .unknown
  legalTimeLimitVerified : Evidence := .unknown
  operativeOrderHistoryVerified : Evidence := .unknown
  firstExcluded : Tick
  deriving Repr

def Deadline.guard (d : Deadline) (f : Nomination) : Guard :=
  let refs := [deadlineId]
  if d.key != f.scope.key then gap "Gerichtliche Frist ist genau dieser Auswahl und Zuwendung zugeordnet" refs
  else .all [f.assignedTo d.chooser,
    .check "Nachlassgericht, Beteiligter, Antrag und Fristsetzungsbeschluss sind bezeichnet"
      (!d.court.isEmpty && !d.applicant.isEmpty && !d.application.isEmpty && !d.order.isEmpty),
    d.request.byTime s!"Antrag {d.application} des Beteiligten {d.applicant}" f.scope.asOf refs,
    fact "Der Antragsteller ist Beteiligter und sein Antrag betrifft genau diese Auswahlperson und Erklärung"
      d.standingAndApplicationLegallyQualified refs,
    d.issued.byTime s!"Erlass des Fristsetzungsbeschlusses {d.order} durch {d.court}" f.scope.asOf refs,
    d.properlyNotified.byTime s!"Rechtlich maßgebliche Bekanntgabe der gesetzten Frist an {d.chooser}" f.scope.asOf refs,
    fact "Zuständiges Nachlassgericht hat der bezeichneten Auswahlperson wirksam eine Frist zur Erklärung bestimmt"
      d.probateOrderSetsDeadlineForThisChooser refs,
    match d.request.time, d.issued.time, d.properlyNotified.time with
    | some a, some b, some c => .check "Erbfall, Antrag, Entscheidung, Bekanntgabe und Fristende folgen aufeinander"
        (f.scope.key.fall ≤ a && a ≤ b && b ≤ c && c < d.firstExcluded)
    | _, _, _ => gap "Chronologie der Antragstellung, wirksamen Fristsetzung und Bekanntgabe ist festgestellt" refs,
    fact s!"Die gerichtliche Frist ist rechtlich bestimmt und bei t={d.firstExcluded} erstmals verstrichen"
      d.legalTimeLimitVerified refs,
    if d.operativeOrderHistoryVerified == .yes then
      fact "Verfahrensakte bestätigt, dass diese Frist ohne Änderung maßgeblich ist" .yes refs
    else gap "Mögliche Änderungen, frühere wirksame Fristsetzungen oder Wegfall sind geprüft"
      refs d.operativeOrderHistoryVerified]

inductive Record (α : Type) where
  | event (value : α)
  | examinedNone (history : HistoricalReview)
  | unclear | disputed
  deriving Repr

structure Delivery where
  key : ScopeKey
  payer : String
  receivedBy : String
  performance : String
  receipt : Observed := {}
  fulfilsExactlyThisLegacy : Evidence := .unknown
  deriving Repr

structure Facts where
  nomination : Nomination
  declarations : List Action := []
  declarationHistory : Option HistoricalReview := none
  inability : Record Inability := .unclear
  deadline : Record Deadline := .unclear
  actualDelivery : Option Delivery := none
  divisionDifferent : Evidence := .unknown
  deriving Repr

def Facts.scope (f : Facts) : Scope := f.nomination.scope

def Facts.relevantDeclarations (f : Facts) : List Action :=
  f.declarations.filter (·.key == f.scope.key)

def Facts.noDeclaration (f : Facts) (through : Tick) (criterion : Action → Guard) (refs : List String) : Guard :=
  let declarations := f.relevantDeclarations
  .all [roster (declarations.map (·.id)) 0 refs,
    match f.declarationHistory with
    | some record => record.closed f.nomination through refs
    | none => gap "Vollständige Erklärungsakte für diesen Zeitraum und diese Auswahlperson" refs,
    .deny (.any (declarations.map criterion))]

def Facts.inabilityBy (f : Facts) (t : Tick) : Guard :=
  let refs := [inabilityId, receiptRef]
  match f.inability with
  | .event e =>
    match e.inability.time with
    | some atTime =>
      if t < atTime then
        excludesIfKnown (e.guard f.nomination) "Erstes rechtlich maßgebliches Unvermögen ist verifiziert" refs
      else .all [e.guard f.nomination,
        f.noDeclaration atTime (fun a => a.competesWithInability f.nomination atTime) refs]
    | none => gap "Zeitpunkt des Unvermögens und Erklärungsstand dort sind ermittelt" refs
  | .examinedNone h => excludesIfKnown (h.closed f.nomination t refs)
      "Ausfall der Auswahlperson wurde in der vollständigen Akte geprüft" refs
  | .unclear => gap "Ob der Berufene die Auswahl treffen kann, ist geklärt" refs
  | .disputed => fact "Ein Unvermögen der Auswahlperson ist streitig" .disputed refs

def Facts.deadlineBy (f : Facts) (t : Tick) : Guard :=
  let refs := [deadlineId, receiptRef]
  match f.deadline with
  | .event d =>
    if t < d.firstExcluded then
      excludesIfKnown (d.guard f.nomination) "Nur eine spätere gerichtlich gesetzte Frist ist in der Verfahrensakte belegt" refs
    else .all [d.guard f.nomination, f.noDeclaration d.firstExcluded
      (fun a => a.timely f.nomination d.order d.firstExcluded) refs]
  | .examinedNone h => excludesIfKnown (h.closed f.nomination t refs)
      "Fristsetzung und Fristablauf wurden in der vollständigen Gerichtsakte geprüft" refs
  | .unclear => gap "Gerichtliche Fristsetzung und ihr Ablauf sind für die Auswahlperson geklärt" refs
  | .disputed => fact "Fristsetzung oder Fristablauf ist streitig" .disputed refs

def Facts.jointCreditorsBy (f : Facts) (t : Tick) : Guard :=
  .all [f.nomination.authority, .check "Auswahlverhältnis liegt im zeitlich bewerteten Rahmen"
      (f.scope.key.fall ≤ t && t ≤ f.scope.asOf),
    .any [f.inabilityBy t, f.deadlineBy t]]

def Action.earlierDifferentEffect (a other : Action) (f : Nomination) (atTime : Tick) : Guard :=
  if other.id == a.id || other.selected == a.selected then .bottom
  else .all [other.effective f,
    earlyMark ((other.stamp f).map (·.time)) atTime (Action.refs f)]

def Facts.choiceEffect (f : Facts) (a : Action) : Guard :=
  let refs := Action.refs f.nomination
  .all [a.effective f.nomination,
    .check "Die überprüfte Auswahlerklärung ist in dieser Vorgangsakte erfasst"
      (f.relevantDeclarations.any (fun row => row.id == a.id && row.chooser == a.chooser &&
        row.addressee == a.addressee && row.selected == a.selected && row.declared.time == a.declared.time)),
    match (a.stamp f.nomination).map (·.time) with
    | some t => .all [.deny (f.jointCreditorsBy t), f.noDeclaration t (a.earlierDifferentEffect · f.nomination t) refs]
    | none => gap "Wirkungszeit der Auswahl zur Abgrenzung eines vorherigen Übergangs ist bestimmt" refs]

def Facts.provedJointTime (f : Facts) : Option Tick :=
  let failure := match f.inability with
    | .event e => e.inability.time.filter fun t => (f.inabilityBy t).established
    | _ => none
  let endOfTerm := match f.deadline with
    | .event d => (some d.firstExcluded).filter fun t => (f.deadlineBy t).established
    | _ => none
  match failure, endOfTerm with
  | some a, some b => some (min a b)
  | some a, none => some a
  | none, some b => some b
  | none, none => none

/-- Die Übergabe an § 428 bezeichnet eine belegt bestehende Gesamtgläubigerlage
    für dieselbe Leistung. Der früheste Beginn kann bei offener Vorgeschichte früher liegen. -/
def Facts.toJointCreditors? (f : Facts)
    (debt : MultipleCreditorsAndIndivisiblePerformance.DemandRef)
    (isThisExistingLegacyDebt : Evidence) :
    Option MultipleCreditorsAndIndivisiblePerformance.JointCreditors := do
  let t ← f.provedJointTime
  let l := f.nomination
  if !(f.jointCreditorsBy t).established || l.candidates.contains l.burden.holder ||
      debt.debtor != l.burden.holder || debt.promised != l.scope.benefit || debt.debt.isEmpty ||
      isThisExistingLegacyDebt != .yes then none
  else
    some ⟨{
      key := debt
      creditors := l.candidates
      origin := ⟨"Belegter Eintritt des § 2151 Abs. 3", t, .yes⟩
      asOf := l.scope.asOf
      pinnedRegimeApplies := .yes
      sameUnderlyingObligation := .yes
      rosterComplete := .yes }, .yes, .yes⟩

def Facts.noDivision (f : Facts) : Guard :=
  let refs := [noDivisionId, creditorRef]
  .all [f.scope.gift.inDoubt refs,
    .deny (fact "Abweichende Pflicht zur Teilung ist für dieses Vermächtnis rechtlich festgestellt" f.divisionDifferent refs),
    match f.actualDelivery with
    | none => gap "Ein Bedachter hat das bezeichnete Vermächtnis tatsächlich erhalten" refs
    | some d =>
      if d.key != f.scope.key then gap "Leistungsakte betrifft dieselbe Zuwendung und denselben Umfang" refs
      else .all [.check "Empfänger ist Bedachter und der Leistende konkret Beschwerter"
          (f.nomination.candidates.contains d.receivedBy && d.payer == f.nomination.burden.holder &&
            !d.performance.isEmpty),
        d.receipt.byTime s!"Bedachter {d.receivedBy} erhält die Leistung {d.performance}" f.scope.asOf refs,
        fact "Leistung erfüllt gerade dieses Vermächtnis in dem geprüften Umfang" d.fulfilsExactlyThisLegacy refs,
        match d.receipt.time with
        | some t => f.jointCreditorsBy t
        | none => gap "Erhalt des Vermächtnisses und Gesamtgläubigerstellung sind zeitlich zugeordnet" refs]]

def Facts.findings (f : Facts) : List (Branch String) :=
  let n := f.nomination
  let s := f.scope.subject
  let inabilityTime := match f.inability with
    | .event e => e.inability.time
    | _ => none
  let deadlineTime := match f.deadline with
    | .event d => some d.firstExcluded
    | _ => none
  [emit "2151-bounded-choice-authorized-by-testator" s
      "Die testamentarische Anordnung überlässt der bezeichneten Person die Auswahl innerhalb des festgelegten Kreises."
      [poolId, thirdChoiceRef, chargeId, defaultChargeId] n.explicit,
   emit "2152-burdened-person-chooses-in-exclusively-alternative-legacy" s
      "Die Auswahl zwischen den alternativ Bedachten obliegt nach der Zweifelsregel der beschwerten Person."
      [alternativeId, poolId] n.alternative,
   emit "2151-nominees-become-joint-creditors-upon-proved-inability" s
      "Die Bedachten sind im geprüften Umfang wegen des festgestellten Unvermögens der Auswahlperson Gesamtgläubiger."
      [inabilityId, creditorRef] (f.inabilityBy f.scope.asOf) inabilityTime,
   emit "2151-nominees-become-joint-creditors-upon-operative-expiry-of-court-deadline" s
      "Die Bedachten sind wegen des wirksamen Fristablaufs ohne rechtzeitig erfolgte Bestimmung Gesamtgläubiger."
      [deadlineId, creditorRef] (f.deadlineBy f.scope.asOf) deadlineTime,
   emit "2151-legatee-receiving-performance-generally-owes-no-division" (s ++ " · " ++
      (f.actualDelivery.map (·.receivedBy)).getD "Empfänger offen")
      "Der Bedachte, der das Vermächtnis in der Gesamtgläubigerlage tatsächlich erhält, ist im geprüften Zweifelsfall von einer Teilung frei."
      [noDivisionId, inabilityId, deadlineId, creditorRef] f.noDivision
      (f.actualDelivery.bind (·.receipt.time))] ++
  f.declarations.flatMap fun a =>
    let refs := Action.refs n
    let t := (a.stamp n).map (·.time)
    let subject := s ++ " · " ++ a.selected ++ " · " ++ a.id
    [emit "2151-choice-declared-effectively-to-statutory-recipient" subject
       "Für die Auswahlerklärung ist der wirksame Zugang beim gesetzlich maßgeblichen Empfänger belegt."
       refs (a.effective n) t,
     emit "2151-effective-choice-determines-named-legatee" subject
       "Die wirksame Bestimmung benennt diese Person für das Vermächtnis im ausgewiesenen Umfang."
       (refs ++ [inabilityId, deadlineId]) (f.choiceEffect a) t]

end Selection

theorem Selection.Facts.joint_creditors_require_one_proved_trigger (f : Selection.Facts) (t : Tick)
    (h : (f.jointCreditorsBy t).established = true) :
    (f.inabilityBy t).Holds true ∨ (f.deadlineBy t).Holds true := by
  have evidence := (Guard.established_iff (f.jointCreditorsBy t) true).mp h
  exact evidence.2.2

namespace Examples

private def scope (id : String) : Scope :=
  ⟨⟨⟨⟨id, "", 90, .yes⟩, "Testament Ada", "Ada", Observed.at 5⟩,
    "Vermächtnisklausel", "Nachlass Ada", 20, .yes, .yes, .unknown, .yes⟩,
    "Gemälde G", "gesamte Zuwendung G", .yes⟩

private def direction (s : Scope) : Burden.DirectionCheck := ⟨s.key, "Rechtlich geprüfter Wortlaut für G", .yes⟩

private def personAt (s : Scope) (who : String) (role : Burden.Role) : Burden.RoleAt :=
  ⟨s.key, who, role, s.asOf, .yes⟩

def burden (s : Scope) (who : String) (role : Burden.Role) (d : Burden.Direction) : Burden.Facts :=
  ⟨⟨s, .yes⟩, who, personAt s who role, d⟩

def defaultHeir (id : String) : Burden.Facts :=
  let s := scope id
  burden s "Karla" .heir (.noOtherInstruction (direction s))

def designatedLegatee (id : String) : Burden.Facts :=
  let s := scope id
  burden s "Lea" .legatee (.appoints (direction s) "Lea")

def heirRatios (id : String) : Allocation.Facts :=
  let s := scope id
  let karla := burden s "Karla" .heir (.noOtherInstruction (direction s))
  let jurij := burden s "Jurij" .heir (.noOtherInstruction (direction s))
  ⟨⟨s, .yes⟩, .amongHeirs, [⟨karla, .heirShare (mkRat 1 8), .yes⟩, ⟨jurij, .heirShare (mkRat 3 8), .yes⟩],
    .yes, "", .no⟩

def legacyRatios (id : String) : Allocation.Facts :=
  let s := scope id
  let lea := burden s "Lea" .legatee (.appoints (direction s) "Lea")
  let gita := burden s "Gita" .legatee (.appoints (direction s) "Gita")
  ⟨⟨s, .yes⟩, .amongLegatees,
    [⟨lea, .benefitsValue 10 "Einheitliche Wertermittlung", .yes⟩,
      ⟨gita, .benefitsValue 30 "Einheitliche Wertermittlung", .yes⟩], .yes, "Einheitliche Wertermittlung", .no⟩

private def incompletelyValued (id : String) : Allocation.Facts :=
  let f := legacyRatios id
  {f with entries := f.entries.map (fun r => if r.burden.holder == "Lea" then {r with base := .unclear} else r)}

def excludedItem (id : String) : ExcludedThing.Facts :=
  let s := scope id
  { scope := s
    institutedHeir := "Karla"
    heirAtFall := {personAt s "Karla" .heir with time := s.key.fall}
    belongsToEstateAtFall := .yes
    appointedByOperativeTestament := .yes
    testamentActuallyKeepsItemFromThisHeir := .yes
    statutory := .certified ⟨s.key, s.asOf, [⟨"Nora", .privateHeir, .yes⟩], .yes, .yes⟩ }

def excludedState (id : String) : ExcludedThing.Facts :=
  let f := excludedItem id
  let s := f.scope
  let state : SuccessionArrangements.StateHeir.Facts := {
    context := ⟨id, "Gesetzliche Vergleichsberechnung", s.key.testator, s.key.estate, s.key.fall, s.asOf, .yes, .yes, .yes⟩
    relativeEntitled := .no
    spouseEntitled := .no
    lifePartnerEntitled := .no
    lastDomicileAtFall := .abroad }
  {f with statutory := .computedState s.key state .yes}

def advanceLegacy (id : String) : AdvanceLegacy.Facts :=
  let f := defaultHeir id
  ⟨f, f.holder, f.roleAtIssue, .yes⟩

open Selection (Nomination Actor HistoricalReview)

def nomination (id : String) (chooser : Actor := .bearer) : Nomination :=
  let f := defaultHeir id
  ⟨f, ["Nora", "Mika"], .yes, .unknown, .express (direction f.legacy.scope) chooser⟩

def alternativeNomination (id : String) : Nomination :=
  let f := nomination id
  {f with exactlyOneOfThemInAlternative := .yes, mandate := .noDifferentDesignation (direction f.scope)}

def history (n : Nomination) (complete : Evidence := .yes) : HistoricalReview :=
  ⟨n.scope.key, (n.actor.map n.who).getD "", n.scope.asOf, complete⟩

def selection (n : Nomination) : Selection.Facts := {
  nomination := n
  declarationHistory := some (history n)
  inability := .examinedNone (history n)
  deadline := .examinedNone (history n)
  divisionDifferent := .no }

def act (n : Nomination) (person : String := "Nora") (dispatch : Tick := 42) (access : Tick := 44)
    (declaration : String := "Auswahl 1") : Selection.Action :=
  let chooser := (n.actor.map n.who).getD ""
  let addressee := (n.addressee person).getD ""
  { key := n.scope.key
    id := declaration
    chooser := chooser
    selected := person
    addressee := addressee
    declared := Observed.at dispatch
    expresslyChoosesPersonForLegacy := .yes
    authorityAtDeclaration := .yes
    receipt := .checked declaration addressee ⟨dispatch, access, .yes, .yes⟩ }

def inability (n : Nomination) : Selection.Inability := {
  key := n.scope.key
  chooser := (n.actor.map n.who).getD ""
  event := "Bestimmer fällt definitiv aus"
  inability := Observed.at 50
  actuallyCannotDecide := .yes
  firstRelevantInabilityInHistory := .yes }

def courtDeadline (n : Nomination) : Selection.Deadline := {
  key := n.scope.key
  chooser := (n.actor.map n.who).getD ""
  court := "Nachlassgericht"
  application := "Antrag F"
  applicant := "Mika"
  request := Observed.at 35
  standingAndApplicationLegallyQualified := .yes
  order := "Beschluss F"
  issued := Observed.at 38
  properlyNotified := Observed.at 41
  probateOrderSetsDeadlineForThisChooser := .yes
  legalTimeLimitVerified := .yes
  operativeOrderHistoryVerified := .yes
  firstExcluded := 70 }

def withDeadline (n : Nomination) : Selection.Facts :=
  {selection n with deadline := .event (courtDeadline n)}

def fulfilled (n : Nomination) : Selection.Delivery :=
  ⟨n.scope.key, n.burden.holder, "Nora", "Übergabe G", Observed.at 75, .yes⟩

private def report (s : Scope) (description : String) (facts : List (Branch String)) (issues : List String := []) :
    PackageCase :=
  ({s.gift.will.review with description := description} : TestamentaryDesignations.Evaluation).toCase facts issues

private def reportBurden (f : Burden.Facts) (description : String) : PackageCase :=
  report f.legacy.scope description f.findings

private def reportAllocation (f : Allocation.Facts) (description : String) : PackageCase :=
  report f.legacy.scope description f.findings
    ["Gemischte Gruppen von Erben und Vermächtnisnehmern, gruppenübergreifende Haftung und externe Bewertung sind gesondert zu prüfen."]

private def reportExcluded (f : ExcludedThing.Facts) (who description : String) : PackageCase :=
  report f.scope description (f.findings who)
    ["Geprüft wird die Vermächtniszuordnung. Leistung, dinglicher Vollzug und übriger Erwerb sind eigene Rechtsfragen."]

private def reportAdvance (f : AdvanceLegacy.Facts) (description : String) : PackageCase :=
  report f.burden.legacy.scope description f.findings
    ["Geprüft wird der Vermächtnischarakter. Ob ein Anspruch gegenüber weiteren Personen besteht oder durchsetzbar ist, hat eigene Voraussetzungen."]

private def reportSelection (f : Selection.Facts) (description : String) (issues : List String := []) : PackageCase :=
  report f.scope description f.findings issues

def cases : List PackageCase := [
  reportBurden (defaultHeir "V2147-erbe-auffangregel") "Beim Vermächtnis des Gemäldes G hat Ada keine andere Beschwer bestimmt. Karla ist Erbin.",
  reportBurden (designatedLegatee "V2147-ausdruecklich-beschwerte-vermaechtnisnehmerin")
    "Ada hat die festgestellte Vermächtnisnehmerin Lea mit der Zuwendung des Gemäldes G beschwert.",
  let f := defaultHeir "V2147-andere-zuordnung"
  reportBurden {f with direction := .appoints (direction f.legacy.scope) "Lea"}
    "Karla ist Erbin. Für denselben Umfang hat Ada stattdessen Lea bestimmt.",
  let f := defaultHeir "V2147-auslegung-offen"
  reportBurden {f with direction := .unclear}
    "Karlas Erbenstellung ist geklärt. Ob Ada die Beschwer abweichend zugewiesen hat, bleibt offen.",
  reportAllocation (heirRatios "V2148-belastete-erben-anteilig")
    "Die zwei beschwerten Erben halten 1/8 und 3/8 des Nachlasses. Der restliche Erbteil ist in diesem Umfang unbelastet.",
  reportAllocation (legacyRatios "V2148-belastete-vermaechtnisnehmer-nach-wert")
    "Die zwei mit demselben Vermächtnis Beschwerten erhalten Vermächtnisse mit den einheitlich ermittelten Werten zehn und dreißig.",
  reportAllocation (incompletelyValued "V2148-fehlender-wert")
    "Zwei beschwerte Vermächtnisnehmer sind festgestellt. Der Wert eines Vermächtnisses ist weiterhin unbestimmt.",
  let f := heirRatios "V2148-vorrang-verteilungsschluessel"
  reportAllocation {f with otherDirection := .yes} "Ada hat die Last in diesem Umfang nach einem eigenen Schlüssel verteilt.",
  reportExcluded (excludedItem "V2149-nora-gesetzliche-vergleichserbin") "Nora"
    "Ada lässt das Gemälde G ihrer eingesetzten Erbin Karla ausdrücklich nicht zufallen. Nora gehört beim Erbfall zum gesetzlichen Erbkreis.",
  reportExcluded (excludedState "V2149-bund-faellt-nicht-in-beguenstigtenkreis") "Bund"
    "Der Bund wäre in der gesetzlichen Vergleichsfolge Erbe. Der Wille über das vorenthaltene Gemälde ist festgestellt.",
  let f := excludedItem "V2149-fehlende-gesetzliche-einordnung"
  reportExcluded {f with statutory := .unclear} "Nora"
    "Aus der Klausel ergibt sich der Ausschluss des Gemäldes. Noras mögliche gesetzliche Erbenstellung ist noch nicht aufgeklärt.",
  let f := excludedItem "V2149-gegenstand-nicht-im-nachlass"
  reportExcluded {f with belongsToEstateAtFall := .no} "Nora"
    "Noras gesetzliche Erbenstellung steht fest. Das in der Klausel genannte Gemälde gehört beim Erbfall einem Dritten.",
  reportAdvance (advanceLegacy "V2150-beschwerte-erbin-empfaengt-vorausvermaechtnis")
    "Ada hat Erbin Karla das Gemälde im Voraus zugewendet. Karla trägt zugleich im geprüften Umfang selbst die Beschwer.",
  let f := advanceLegacy "V2150-beschwer-nur-bei-anderer-person"
  reportAdvance {f with heirRecipient := "Nora"}
    "Die geprüfte Beschwer trifft Karla. Das Vermächtnis ist einer anderen Person zugedacht.",
  let n := nomination "V2151-belastete-erklart-an-ausgewaehlte"
  reportSelection {selection n with declarations := [act n]}
    "Karla ist zur Auswahl befugt und erklärt gegenüber der gewählten Nora. Abgabe bei t=42 und rechtlich wirksamer Zugang bei t=44 stehen fest.",
  let n := nomination "V2151-dritter-erklart-an-beschwerte" (.third "Ruth")
  reportSelection {selection n with declarations := [act n]}
    "Ruth darf aus Nora und Mika wählen. Ihre Bestimmung Noras erreicht die Beschwerte Karla.",
  let n := nomination "V2151-dritter-falscher-empfaenger" (.third "Ruth")
  let a := act n
  let wrong := {a with addressee := a.selected, receipt := .checked a.id a.selected ⟨42, 44, .yes, .yes⟩}
  reportSelection {selection n with declarations := [wrong]}
    "Ruth erklärt die Auswahl gegenüber Nora persönlich. Die erforderliche Erklärung gegenüber Karla ist nicht erfolgt.",
  let n := nomination "V2151-auswahl-ausserhalb-kreis"
  reportSelection {selection n with declarations := [act n "Luc"]} "Karla wählt Luc. Ada hat ausschließlich Nora und Mika bezeichnet.",
  let n := nomination "V2151-unvermoegen-und-tatsaechlicher-erhalt"
  reportSelection {selection n with inability := .event (inability n), actualDelivery := some (fulfilled n)}
    "Karla kann die Auswahl ab t=50 tatsächlich nicht treffen. Es wurde zuvor keine wirksame Bestimmung abgegeben. Nora erhält das Gemälde bei t=75.",
  let n := nomination "V2151-bloesse-weigerung"
  reportSelection {selection n with inability := .event {inability n with actuallyCannotDecide := .no}}
    "Karla weigert sich, obwohl sie die Auswahl weiterhin treffen kann. Eine gerichtliche Frist ist nicht gesetzt.",
  let n := nomination "V2151-verstrichene-frist-vollstaendige-akte"
  reportSelection (withDeadline n)
    "Das Nachlassgericht setzt Karla auf Mikas Antrag wirksam eine bei t=70 endende Frist. Die vollständige Akte belegt keine fristwahrende Erklärung.",
  let n := nomination "V2151-verstrichene-frist-offene-akte"
  reportSelection {withDeadline n with declarationHistory := some (history n .unknown)}
    "Das Nachlassgericht setzt wirksam dieselbe Frist. Zur Vollständigkeit der Erklärungsakte fehlen Angaben.",
  let n := nomination "V2151-rechtzeitige-auswahl"
  reportSelection {withDeadline n with declarations := [act n]}
    "Die Bestimmung erreicht Nora bei t=44 vor der gerichtlich bestimmten ersten ausgeschlossenen Zeitmarke t=70.",
  let n := nomination "V2151-auswahl-erst-nach-frist"
  reportSelection {withDeadline n with declarations := [act n "Nora" 72 75]}
    "Die gerichtliche Frist ist bei t=70 verstrichen. Die laufende Erklärungsakte enthält erst bei t=72 eine Abgabe.",
  let n := nomination "V2151-abgabe-vor-zugang-nach-frist-zeitpunkt-offen"
  reportSelection {withDeadline n with declarations := [act n "Nora" 65 75]}
    "Karla gibt die Bestimmung bei t=65 ab. Sie geht Nora bei t=75 zu. Welches Ereignis die Frist bei t=70 wahrt, ist offen.",
  let n := nomination "V2151-belegte-abgabe-wahrt-frist"
  reportSelection {withDeadline n with declarations := [{act n "Nora" 65 75 with timing := some ⟨"Beschluss F", 70, 65, .yes⟩}]}
    "Der rechtlich geprüfte Fristbefund ordnet derselben Erklärung die Abgabe bei t=65 zu. Ihr Empfang ist erst bei t=75 festgestellt.",
  let n := nomination "V2151-zugang-nach-ausfall-der-auswahlperson"
  reportSelection {selection n with declarations := [act n "Nora" 42 55], inability := .event (inability n)}
    "Karla gibt bei t=42 eine wirksame Auswahl ab. Sie geht trotz des erst später bei t=50 eingetretenen Unvermögens bei t=55 rechtlich wirksam zu.",
  let n := nomination "V2151-kein-beleg-fuer-erhalt"
  reportSelection {selection n with inability := .event (inability n)}
    "Karla kann nicht entscheiden. Die Gesamtgläubigerlage steht fest. Eine Leistung an Nora oder Mika ist noch nicht festgestellt.",
  let n := nomination "V2151-testamentarische-teilungspflicht"
  reportSelection {selection n with inability := .event (inability n), actualDelivery := some (fulfilled n), divisionDifferent := .yes}
    "Nach festgestelltem Ausfall der Auswahlperson erhält Nora das Vermächtnis. Die Verfügung enthält eine eigenständige Pflicht zur Teilung.",
  let n := alternativeNomination "V2152-beschwerte-auswahl-im-zweifel"
  reportSelection {selection n with declarations := [act n]}
    "Genau eine von Nora und Mika soll G erhalten. Die ausgelegte Verfügung bestimmt keine andere Auswahlperson.",
  let id := "V2152-vorrang-ausdruecklicher-auswahl-durch-dritte"
  let n := {nomination id (.third "Ruth") with exactlyOneOfThemInAlternative := .yes}
  reportSelection {selection n with declarations := [act n]}
    "Genau eine von Nora und Mika soll G erhalten. Ada bestimmt ausdrücklich Ruth zur Auswahlperson.",
  let n := alternativeNomination "V2152-exklusive-alternative-offen"
  reportSelection (selection {n with exactlyOneOfThemInAlternative := .unknown})
    "Nora und Mika sind als Kreis bezeichnet. Ob Ada nur einen von beiden mit G bedenken wollte, konnte noch nicht festgestellt werden."]

theorem burden_roles_and_default_depend_on_proved_testamentary_allocation :
    let heir := defaultHeir "Beweis §2147 Erbe"
    let legatee := designatedLegatee "Beweis §2147 Vermächtnis"
    heir.defaultHeir.established = true ∧ heir.express.established false = true ∧
    legatee.express.established = true ∧ legatee.defaultHeir.established false = true ∧
    ({heir with direction := .unclear} : Burden.Facts).burdened.established = false ∧
    ({heir with direction := .unclear} : Burden.Facts).burdened.established false = false ∧
    ({legatee with roleAtIssue := {legatee.roleAtIssue with role := .other}} : Burden.Facts).express.established false = true := by decide

theorem burden_weights_normalize_only_within_a_complete_group :
    let a := heirRatios "Beweis §2148 Erbquoten"
    let b := legacyRatios "Beweis §2148 Wert"
    let c := incompletelyValued "Beweis §2148 offen"
    a.shares = some [("Karla", mkRat 1 4), ("Jurij", mkRat 3 4)] ∧
    b.shares = some [("Lea", mkRat 1 4), ("Gita", mkRat 3 4)] ∧
    c.statute.established = true ∧ c.shares = none ∧ c.computableShares.established false = false ∧
    ({a with otherDirection := .yes} : Allocation.Facts).statute.established false = true := by decide

theorem excluded_item_goes_to_private_statutory_heir_and_fisc_never_in_this_route :
    let privateHeir := excludedItem "Beweis §2149 private Vergleichserbin"
    let state := excludedState "Beweis §2149 Fiskus"
    (privateHeir.bequeathedTo "Nora").established = true ∧
    (privateHeir.recognize? "Nora").map (·.beneficiary) = some "Nora" ∧
    (state.fiscExcluded "Bund").established = true ∧ (state.bequeathedTo "Bund").established false = true ∧
    (({privateHeir with statutory := .unclear} : ExcludedThing.Facts).bequeathedTo "Nora").established false = false ∧
    (({privateHeir with belongsToEstateAtFall := .no} : ExcludedThing.Facts).bequeathedTo "Nora").established false = true := by decide

theorem advance_legacy_retains_its_character_exactly_in_tested_self_burden :
    let a := advanceLegacy "Beweis §2150"
    a.legacyDespiteSelfBurden.established = true ∧
    ({a with heirRecipient := "Nora"} : AdvanceLegacy.Facts).legacyDespiteSelfBurden.established false = true ∧
    ({a with testamentaryBenefitToThisHeir := .unknown} : AdvanceLegacy.Facts).legacyDespiteSelfBurden.established false = false := by decide

theorem selection_roles_identify_distinct_recipients_and_bound_nominee_set :
    let n := nomination "Beweis §2151 Auswahlträger" (.third "Ruth")
    let m := nomination "Beweis §2151 Beschwerte"
    let a := act n
    let d := n.delegation?
    (a.effective n).established = true ∧ a.addressee = "Karla" ∧
    (({a with addressee := "Nora", receipt := .checked a.id "Nora" ⟨42, 44, .yes, .yes⟩} : Selection.Action).effective n).established false = true ∧
    ((act m).effective m).established = true ∧ (act m).addressee = "Nora" ∧
    ((act m "Luc").effective m).established false = true ∧
    d.any (·.authorized.established) = true := by decide

theorem actual_inability_is_required_at_the_statutory_time :
    let n := nomination "Beweis §2151 historischer Ausfall"
    let noneBefore := {selection n with inability := .event (inability n)}
    let refusal := {noneBefore with inability := .event {inability n with actuallyCannotDecide := .no}}
    (noneBefore.inabilityBy 50).established = true ∧ (noneBefore.inabilityBy 49).established false = true ∧
    (refusal.inabilityBy 50).established false = true := by decide

theorem valid_prior_dispatch_survives_later_inability_and_missing_history_is_open :
    let n := nomination "Beweis §2151 früher abgegeben"
    let a := act n "Nora" 42 55
    let empty := {selection n with inability := .event (inability n)}
    let withAct := {empty with declarations := [a]}
    let openDossier := {empty with declarationHistory := some (history n .unknown)}
    (withAct.inabilityBy 50).established false = true ∧ (withAct.choiceEffect a).established = true ∧
    (openDossier.inabilityBy 50).established = false ∧ (openDossier.inabilityBy 50).established false = false := by decide

theorem same_court_order_timing_is_required_to_displace_fallback_after_late_access :
    let n := nomination "Beweis §2151 Frist"
    let f := withDeadline n
    let a := act n "Nora" 65 75
    let timely := {a with timing := some ⟨"Beschluss F", 70, 65, .yes⟩}
    let late := {a with timing := some ⟨"Beschluss F", 70, 75, .yes⟩}
    let other := {a with timing := some ⟨"Fremder Beschluss", 70, 65, .yes⟩}
    (f.deadlineBy 70).established = true ∧ (f.deadlineBy 69).established false = true ∧
    (({f with declarations := [a]} : Selection.Facts).deadlineBy 75).established = false ∧
    (({f with declarations := [a]} : Selection.Facts).deadlineBy 75).established false = false ∧
    (({f with declarations := [timely]} : Selection.Facts).deadlineBy 75).established false = true ∧
    (({f with declarations := [late]} : Selection.Facts).deadlineBy 75).established = true ∧
    (({f with declarations := [other]} : Selection.Facts).deadlineBy 75).established = false ∧
    (({f with declarations := [other]} : Selection.Facts).deadlineBy 75).established false = false := by decide

theorem actual_delivery_and_absence_of_other_division_are_independent_of_joint_creditorship :
    let n := nomination "Beweis §2151 Gesamtgläubiger"
    let f := {selection n with inability := .event (inability n)}
    let d : MultipleCreditorsAndIndivisiblePerformance.DemandRef := ⟨"Leistungsanspruch G", "Karla", n.scope.benefit⟩
    let delivered := {f with actualDelivery := some (fulfilled n)}
    (f.jointCreditorsBy 75).established = true ∧
    (f.toJointCreditors? d .yes).any (fun c => (c.canChoose "Nora" 75).established) = true ∧
    (f.toJointCreditors? {d with promised := "Anderer Gegenstand"} .yes).isNone = true ∧
    f.noDivision.established = false ∧ f.noDivision.established false = false ∧
    delivered.noDivision.established = true ∧
    ({delivered with divisionDifferent := .yes} : Selection.Facts).noDivision.established false = true := by decide

theorem default_alternative_is_blocked_by_a_proved_distinct_mandate :
    let n := alternativeNomination "Beweis §2152"
    let explicit := nomination "Beweis §2152 mit Dritter" (.third "Ruth")
    n.alternative.established = true ∧ n.explicit.established false = true ∧
    ({explicit with exactlyOneOfThemInAlternative := .yes} : Nomination).alternative.established false = true ∧
    ({n with exactlyOneOfThemInAlternative := .unknown} : Nomination).alternative.established false = false := by decide

end Examples

def package : Package :=
  ⟨"testamentary-legacy-allocation", "BGB §§ 2147–2152 · Beschwer, Vorausvermächtnis und Auswahl unter Bedachten", Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryLegacyAllocation
