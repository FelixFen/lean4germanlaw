import GermanLegalLean.Statutes.BGB.Package

/- ENTWURF — nicht gebaut, nicht juristisch geprüft.
    Paketvorschlag für § 1625 BGB (Ausstattung aus dem Kindesvermögen).
    Kleinste begründbare Lücke im Arbeitsstand der Branch `work` (Commit d41bd77):
    § 1625 ist der einzige Paragraph ohne Regelbindung und ohne jedes Paket
    zwischen den bereits modellierten §§ 1626 ff. (`parental-custody`) und
    der nur als Prämisse bezogenen § 1624-Aussage in `estate-partition`
    (dort Status `premise`, keine Regelbindung — § 1624 ist also ebenfalls
    nicht modelliert, nur bezogen). Die Ausstattungsqualifikation selbst
    (§ 1624 Abs. 1) wird als Prämisse übernommen und hier nicht neu modelliert.
    Siehe README.md in diesem Ordner. -/

namespace GermanLegalLean.BGB.ChildEndowmentFromChildAssets

/-- Quellenanker aus der Quellenakte `child-endowment-from-child-assets.json`. -/
abbrev grantSource := "bgb.1625.1.1.endowment-and-administration"
abbrev presumptionSource := "bgb.1625.1.2.presumption-in-doubt"
abbrev motherSource := "bgb.1625.1.3.corresponding-application-to-mother"

private def premise (label : String) (value : Evidence) (source : String) : Guard :=
  Guard.fact label value [source]

private def branch (id : String) (sources : List String) (subject outcome : String) (guard : Guard)
    (eventAt : Option Tick := none) : Branch String := ⟨id, sources, subject, outcome, guard, eventAt⟩

/-- Eine Ausstattung, die ein Elternteil einem Kind gewährt. -/
structure Endowment where
  grantingParent : String
  child : String
  item : String
  deriving Repr, BEq

/-- § 1625 S. 1 nennt den Vater; S. 2 wendet die Vorschrift auf die Mutter
    entsprechend an. Beide Rollen sind deshalb zulässige Zuwendende. -/
inductive ParentRole where
  | father | mother
  deriving Repr, BEq

/-- Die drei gesetzlichen Grundlagen, kraft derer das Kindesvermögen der
    Verwaltung des Zuwendenden unterliegen kann (§ 1625 S. 1). -/
inductive AdministrationBasis where
  | parentalCustody | guardianship | care | none | unknown
  deriving Repr, BEq

structure Facts where
  key : Endowment
  asOf : Tick
  time : Tick
  grantorRole : ParentRole := .father
  administrationBasis : AdministrationBasis := .unknown
  /-- Prämisse aus § 1624 Abs. 1: Die Zuwendung ist eine Ausstattung
      (Anlass und Zweck nach § 1624, hier nicht neu geprüft). -/
  isEndowment : Evidence := .unknown
  /-- Prämisse: Das Vermögen des Kindes unterliegt der Verwaltung des
      Zuwendenden kraft elterlicher Sorge, Vormundschaft oder Betreuung. -/
  childAssetsAdministered : Evidence := .unknown
  /-- Befund zur Aussage "Die Ausstattung stammt aus dem Kindesvermögen":
      `.yes` = festgestellt aus dem Kindesvermögen, `.no` = festgestellt
      nicht aus dem Kindesvermögen, `.unknown` = Herkunft im Zweifel. -/
  sourceFromChildAssets : Evidence := .unknown
  /-- Befund zur Aussage "Das Kindesvermögen reichte für die Ausstattung aus":
      `.no` = festgestellt nicht ausreichend. Nach der Kommentierung
      (Prütting/Wegen/Weinreich, § 1625 Rn. 1) greift die Vermutung dann
      nicht; diese Schranke steht nicht im Gesetzestext selbst. -/
  childAssetsSufficient : Evidence := .unknown
  deriving Repr

/-- Gemeinsamer Tatbestand: Eine Ausstattung wurde gewährt, das Kindesvermögen
    unterliegt der Verwaltung des Zuwendenden kraft einer der drei gesetzlichen
    Grundlagen, und der Zuwendende ist Vater oder Mutter des Kindes (S. 2). -/
def Facts.scope (f : Facts) : Guard := Guard.all [
  Guard.check "Zuwendender, Kind und Ausstattungsgegenstand sind bezeichnet und der Zuwendende ist nicht das Kind"
    (!f.key.grantingParent.isEmpty && !f.key.child.isEmpty && !f.key.item.isEmpty &&
      f.key.grantingParent != f.key.child),
  Guard.check "Der geprüfte Zeitpunkt liegt spätestens bei der Bewertung" (f.time ≤ f.asOf),
  premise "Die Zuwendung ist eine Ausstattung im Sinne des § 1624 Abs. 1" f.isEndowment grantSource,
  premise "Das Vermögen des Kindes unterliegt der Verwaltung des Zuwendenden" f.childAssetsAdministered grantSource,
  Guard.check "Die Verwaltung beruht auf elterlicher Sorge, Vormundschaft oder Betreuung"
    (f.administrationBasis == .parentalCustody || f.administrationBasis == .guardianship ||
      f.administrationBasis == .care),
  Guard.check "Der Zuwendende ist Vater oder Mutter des Kindes"
    (f.grantorRole == .father || f.grantorRole == .mother)]

/-- Die Herkunft der Mittel ist nicht festgestellt: Weder ist belegt, dass die
    Ausstattung aus dem Kindesvermögen stammt, noch dass sie es nicht tut. -/
private def Facts.inDoubt (f : Facts) : Guard :=
  Guard.check "Die Herkunft der Mittel ist nicht festgestellt" (f.sourceFromChildAssets == .unknown)

/-- Es ist nicht festgestellt, dass das Kindesvermögen für die Ausstattung
    nicht ausreichte. Ist das Gegenteil festgestellt, greift die Vermutung
    nach der Kommentierung nicht (siehe `Facts.childAssetsSufficient`). -/
private def Facts.notInsufficient (f : Facts) : Guard :=
  Guard.check "Es ist nicht festgestellt, dass das Kindesvermögen für die Ausstattung nicht ausreichte"
    (f.childAssetsSufficient != .no)

/-- § 1625 S. 1, Rechtsfolge: Im Zweifel ist anzunehmen, dass die Ausstattung
    aus dem Kindesvermögen gewährt wurde. Die Vermutung ist widerlegbar; sie
    ist eine Auslegungsregel, keine eigenständige Anspruchsgrundlage. -/
def Facts.presumption (f : Facts) : Branch String :=
  branch "presumption-from-child-assets" [grantSource, presumptionSource] f.key.item
    "Im Zweifel ist anzunehmen, dass die Ausstattung aus dem Kindesvermögen gewährt wurde."
    (Guard.all [f.scope, f.inDoubt, f.notInsufficient])
    (some f.time)

/-- Festgestellte Herkunft aus dem Kindesvermögen: Hier greift nicht die
    Vermutung, sondern der festgestellte Befund selbst. -/
def Facts.sourceEstablished (f : Facts) : Branch String :=
  branch "source-established-from-child-assets" [presumptionSource] f.key.item
    "Die Ausstattung stammt aus dem Kindesvermögen (festgestellt, nicht nur vermutet)."
    (Guard.all [f.scope,
      premise "Die Ausstattung stammt aus dem Kindesvermögen" f.sourceFromChildAssets presumptionSource])
    (some f.time)

/-- Die Vermutung greift nicht: Entweder ist festgestellt, dass die Ausstattung
    nicht aus dem Kindesvermögen stammt, oder das Kindesvermögen reichte
    festgestellt nicht für die Ausstattung aus. -/
def Facts.presumptionBarred (f : Facts) : Branch String :=
  branch "presumption-barred" [presumptionSource] f.key.item
    "Die Vermutung greift nicht."
    (Guard.all [f.scope, Guard.any [
      Guard.deny (premise "Die Ausstattung stammt aus dem Kindesvermögen"
        f.sourceFromChildAssets presumptionSource),
      Guard.check "Das Kindesvermögen reichte für die Ausstattung festgestellt nicht aus"
        (f.childAssetsSufficient == .no)]])
    (some f.time)

def Facts.rules (f : Facts) : List (Branch String) :=
  [f.presumption, f.sourceEstablished, f.presumptionBarred]

namespace Examples

/-- Vater gewährt dem Kind eine Ausstattung; das Kindesvermögen steht unter
    seiner Verwaltung kraft elterlicher Sorge; die Herkunft der Mittel ist
    offen; über die Auskömmlichkeit ist nichts festgestellt. -/
private def base : Facts := {
  key := ⟨"Vater V", "Kind K", "Ausbildungsfonds A"⟩,
  time := 10, asOf := 20,
  grantorRole := .father, administrationBasis := .parentalCustody,
  isEndowment := .yes, childAssetsAdministered := .yes,
  sourceFromChildAssets := .unknown, childAssetsSufficient := .unknown }

/-- Mutter gewährt die Ausstattung (S. 2: entsprechende Anwendung); das
    Kindesvermögen steht unter Vormundschaft; die Herkunft aus dem
    Kindesvermögen ist festgestellt. -/
private def motherEstablished : Facts := { base with
  key := ⟨"Mutter M", "Kind K", "Ausbildungsfonds A"⟩,
  grantorRole := .mother, administrationBasis := .guardianship,
  sourceFromChildAssets := .yes, childAssetsSufficient := .yes }

/-- Wie der erste Fall, aber das Kindesvermögen reichte festgestellt nicht
    für die Ausstattung aus: Die Vermutung greift dann nicht. -/
private def insufficientAssets : Facts := { base with
  administrationBasis := .care,
  childAssetsSufficient := .no }

private def demo (id description : String) (f : Facts) : PackageCase :=
  ⟨id, description, f.rules, some f.asOf, [], []⟩

def cases : List PackageCase := [
  demo "ceca-father-doubt-presumption"
    "Vater gewährt Ausstattung; Kindesvermögen unter elterlicher Sorge verwaltet; Herkunft offen; Vermutung greift."
    base,
  demo "ceca-mother-established-source"
    "Mutter gewährt Ausstattung (S. 2); Kindesvermögen unter Vormundschaft; Herkunft aus dem Kindesvermögen festgestellt."
    motherEstablished,
  demo "ceca-insufficient-assets-bars-presumption"
    "Kindesvermögen unter Betreuung verwaltet; Herkunft offen, aber das Kindesvermögen reichte festgestellt nicht aus; Vermutung greift nicht."
    insufficientAssets]

/-- UNGEPRÜFT (kein Build in dieser Umgebung): Im dritten Fall ist die
    Vermutung widerlegt, die Ausschlussfolge gestützt und die festgestellte
    Herkunft aus dem Kindesvermögen widerlegt. -/
theorem insufficientAssetsBarPresumption :
    ((insufficientAssets.rules.find? fun b => b.id == "presumption-from-child-assets").map Branch.supported = some false) ∧
    ((insufficientAssets.rules.find? fun b => b.id == "presumption-barred").map Branch.supported = some true) ∧
    ((insufficientAssets.rules.find? fun b => b.id == "source-established-from-child-assets").map Branch.supported = some false) := by
  decide

end Examples

def package : Package :=
  ⟨"child-endowment-from-child-assets", "Ausstattung aus dem Kindesvermögen (§ 1625 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.ChildEndowmentFromChildAssets
