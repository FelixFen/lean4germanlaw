import GermanLegalLean.Statutes.BGB.Package

/- ENTWURF — lokal gebaut (lake build, HEAD 9873449), nicht juristisch geprüft.
    Paketvorschlag für § 1453 BGB (Verfügung ohne Einwilligung, Gütergemeinschaft).
    Kleinste begründbare Lücke im Arbeitsstand der Branch `work` (Commit d2dacc6):
    § 1453 ist der einzige Paragraph ohne Regelbindung zwischen den bereits
    modellierten §§ 1450–1452 (`community-joint-management`) und §§ 1454–1455
    (`community-joint-individual-powers`); die verwiesenen §§ 1366/1367 sind
    bereits in `marital-property-administration` modelliert.
    Die §§ 293–304 mit § 446 S. 3 sind dagegen bereits abgedeckt
    (`creditor-default`, `creditor-default-effects`, `purchase-risk-and-costs`).
    Siehe README.md in diesem Ordner. -/

namespace GermanLegalLean.BGB.CommunityDispositionWithoutConsent

/-- Quellenanker aus der Quellenakte `community-disposition-without-consent.json`. -/
abbrev bridgeSource := "bgb.1453.1.1.corresponding-application"
abbrev withdrawalSource := "bgb.1453.2.1.third-party-may-withdraw-until-approval"
abbrev knownCommunitySource := "bgb.1453.2.2.false-assertion-after-known-community"
abbrev knownAbsenceSource := "bgb.1453.2.2.known-absence-bars-withdrawal"

private def premise (label : String) (value : Evidence) (source : String) : Guard :=
  Guard.fact label value [source]

private def branch (id : String) (sources : List String) (subject outcome : String) (guard : Guard)
    (eventAt : Option Tick := none) : Branch String := ⟨id, sources, subject, outcome, guard, eventAt⟩

/-- Eine Verfügung eines Ehegatten über ein Recht, das zum Gesamtgut gehören kann. -/
structure Disposition where
  disposingSpouse : String
  otherSpouse : String
  thirdParty : String
  right : String
  deriving Repr, BEq

/-- § 1453 Abs. 1 verweist für Verträge auf § 1366 und für einseitige
    Rechtsgeschäfte auf § 1367; die Unterscheidung ist deshalb falltragend. -/
inductive DispositionKind where
  | contract | unilateral | unknown
  deriving Repr, BEq

structure Facts where
  key : Disposition
  asOf : Tick
  time : Tick
  /-- Prämisse aus §§ 1415 ff.: Gütergemeinschaft besteht. -/
  communityProperty : Evidence := .unknown
  /-- Prämisse aus § 1450: Das Gesamtgut wird gemeinschaftlich verwaltet. -/
  jointManagement : Evidence := .unknown
  /-- Prämisse aus § 1416: Das betroffene Recht gehört zum Gesamtgut. -/
  poolRight : Evidence := .unknown
  /-- Prämisse aus §§ 1450–1452: Die Einwilligung ist für diese Verfügung erforderlich. -/
  consentRequired : Evidence := .unknown
  /-- Befund zur Aussage "Die erforderliche Einwilligung ist erteilt":
      `.yes` = erteilt, `.no` = festgestellt nicht erteilt, `.unknown` = offen. -/
  consentGiven : Evidence := .unknown
  kind : DispositionKind := .unknown
  /-- Befund zur Aussage "Die Genehmigung ist erteilt":
      `.yes` = erteilt, `.no` = festgestellt nicht erteilt, `.unknown` = offen.
      Eine verweigerte Genehmigung als eigener Zustand ist hier nicht
      abgebildet; ihre Folge läuft über die Verweisung auf § 1366 Abs. 4. -/
  approval : Evidence := .unknown
  /-- Der Dritte wusste, dass der Ehegatte in Gütergemeinschaft lebt (§ 1453 Abs. 2 S. 2). -/
  knowsCommunity : Evidence := .unknown
  /-- Der Ehegatte hat wahrheitswidrig behauptet, der andere Ehegatte habe eingewilligt. -/
  falseAssertion : Evidence := .unknown
  /-- Dem Dritten war beim Abschluss bekannt, dass der andere Ehegatte nicht eingewilligt hatte. -/
  knowsMissingConsent : Evidence := .unknown
  deriving Repr

/-- Gemeinsamer Tatbestand: Gütergemeinschaft, gemeinschaftliche Verwaltung,
    Gesamtgutszugehörigkeit, erforderliche Einwilligung, die festgestellt
    nicht erteilt wurde. Ob die Einwilligung "erforderlich" ist, wird hier
    nicht entschieden, sondern aus §§ 1450–1452 als Prämisse übernommen. -/
def Facts.scope (f : Facts) : Guard := Guard.all [
  Guard.check "Ehegatten, Dritter und betroffenes Recht sind bezeichnet und die Ehegatten sind verschieden"
    (!f.key.disposingSpouse.isEmpty && !f.key.otherSpouse.isEmpty && !f.key.thirdParty.isEmpty &&
      !f.key.right.isEmpty && f.key.disposingSpouse != f.key.otherSpouse),
  Guard.check "Der geprüfte Zeitpunkt liegt spätestens bei der Bewertung" (f.time ≤ f.asOf),
  premise "Gütergemeinschaft besteht" f.communityProperty bridgeSource,
  premise "Das Gesamtgut wird gemeinschaftlich verwaltet" f.jointManagement bridgeSource,
  premise "Das betroffene Recht gehört zum Gesamtgut" f.poolRight bridgeSource,
  premise "Die Einwilligung des anderen Ehegatten ist für diese Verfügung erforderlich"
    f.consentRequired bridgeSource,
  Guard.deny (premise "Die erforderliche Einwilligung ist erteilt" f.consentGiven bridgeSource)]

/-- § 1453 Abs. 1 S. 1: Die Verfügung ohne erforderliche Einwilligung verweist
    auf § 1366 Abs. 1, 3, 4 und § 1367 entsprechend. Dieser Zweig stellt nur
    die Verweisung fest; die Rechtsfolgen stehen in `marital-property-administration`
    (Aussagen bgb.1366.* und bgb.1367.1) und werden hier nicht wiederholt.
    Beachte: § 1366 Abs. 2 ist von der Verweisung ausdrücklich nicht erfasst;
    Abs. 2 des § 1453 regelt den Widerruf selbst. -/
def Facts.bridge (f : Facts) : Branch String :=
  branch "corresponding-application-applies" [bridgeSource] f.key.right
    "Für diese Verfügung gelten die Vorschriften des § 1366 Abs. 1, 3, 4 und des § 1367 entsprechend."
    f.scope (some f.time)

private def Facts.isContract (f : Facts) : Guard :=
  Guard.check "Die Verfügung ist ein Vertrag" (f.kind == .contract)

private def Facts.notApproved (f : Facts) (source : String) : Guard :=
  Guard.deny (premise "Die Genehmigung ist erteilt" f.approval source)

/-- § 1453 Abs. 2: Der Dritte kann den Vertrag bis zur Genehmigung widerrufen.
    Die Schranken aus S. 2 sind eingearbeitet: Wer die Gütergemeinschaft nicht
    kannte, kann widerrufen; wer sie kannte, nur bei wahrheitswidriger Behauptung
    der Einwilligung; und wer beim Abschluss wusste, dass nicht eingewilligt
    wurde, kann auch dann nicht widerrufen. -/
def Facts.withdrawalPermitted (f : Facts) : Branch String :=
  let knowsCommunity := premise "Der Dritte wusste, dass der Ehegatte in Gütergemeinschaft lebt"
    f.knowsCommunity knownCommunitySource
  let falseAssertion := premise
    "Der Ehegatte hat wahrheitswidrig behauptet, der andere Ehegatte habe eingewilligt"
    f.falseAssertion knownCommunitySource
  let knowsMissing := premise
    "Dem Dritten war beim Abschluss des Vertrags bekannt, dass der andere Ehegatte nicht eingewilligt hatte"
    f.knowsMissingConsent knownAbsenceSource
  branch "third-party-withdrawal-permitted" [withdrawalSource, knownCommunitySource, knownAbsenceSource]
    f.key.right
    "Der Dritte kann den Vertrag bis zur Genehmigung widerrufen."
    (Guard.all [f.scope, f.isContract, f.notApproved withdrawalSource, Guard.deny knowsMissing,
      Guard.any [Guard.deny knowsCommunity, Guard.all [knowsCommunity, falseAssertion]]])
    (some f.time)

/-- § 1453 Abs. 2 S. 2, 2. Halbsatz: Die Kenntnis vom Fehlen der Einwilligung
    beim Abschluss schließt den Widerruf auch im Fall der wahrheitswidrigen
    Behauptung aus. Dieser Zweig und `withdrawalPermitted` schließen einander
    aus; ein Fall darf nicht beide zugleich stützen. -/
def Facts.withdrawalBarred (f : Facts) : Branch String :=
  branch "third-party-withdrawal-barred" [knownAbsenceSource] f.key.right
    "Der Dritte kann nicht widerrufen, weil ihm beim Abschluss des Vertrags bekannt war, dass der andere Ehegatte nicht eingewilligt hatte."
    (Guard.all [f.scope, f.isContract, f.notApproved knownAbsenceSource,
      premise "Dem Dritten war beim Abschluss des Vertrags bekannt, dass der andere Ehegatte nicht eingewilligt hatte"
        f.knowsMissingConsent knownAbsenceSource])
    (some f.time)

def Facts.rules (f : Facts) : List (Branch String) :=
  [f.bridge, f.withdrawalPermitted, f.withdrawalBarred]

namespace Examples

/-- Grundstücksverkauf ohne Einwilligung; der Dritte kannte die Gütergemeinschaft
    nicht und wusste nichts vom Fehlen der Einwilligung; die Genehmigung steht aus. -/
private def base : Facts := {
  key := ⟨"Ehemann A", "Ehefrau B", "Dritter C", "Grundstück G"⟩,
  time := 10, asOf := 20,
  communityProperty := .yes, jointManagement := .yes, poolRight := .yes,
  consentRequired := .yes, consentGiven := .no, kind := .contract,
  approval := .no, knowsCommunity := .no, falseAssertion := .unknown,
  knowsMissingConsent := .no }

/-- Der Dritte kannte die Gütergemeinschaft; der Ehemann behauptete wahrheitswidrig,
    die Ehefrau habe eingewilligt; vom Fehlen der Einwilligung wusste der Dritte nichts. -/
private def knownCommunityFalseAssertion : Facts := { base with
  knowsCommunity := .yes, falseAssertion := .yes }

/-- Wie der vorige Fall, aber der Dritte wusste beim Abschluss, dass die Ehefrau
    nicht eingewilligt hatte: Der Widerruf ist dann auch hier ausgeschlossen. -/
private def knownAbsence : Facts := { knownCommunityFalseAssertion with
  knowsMissingConsent := .yes }

private def demo (id description : String) (f : Facts) : PackageCase :=
  ⟨id, description, f.rules, some f.asOf, [], []⟩

def cases : List PackageCase := [
  demo "cdwc-contract-no-consent"
    "Vertrag über Gesamtgut ohne erforderliche Einwilligung; Dritter ohne Kenntnis der Gütergemeinschaft; Genehmigung steht aus."
    base,
  demo "cdwc-known-community-false-assertion"
    "Dritter kannte die Gütergemeinschaft; wahrheitswidrige Behauptung der Einwilligung; keine Kenntnis vom Fehlen der Einwilligung."
    knownCommunityFalseAssertion,
  demo "cdwc-known-absence-bars-withdrawal"
    "Dritter wusste beim Abschluss, dass der andere Ehegatte nicht eingewilligt hatte; Widerruf ausgeschlossen, Verweisung greift."
    knownAbsence]

/-- UNGEPRÜFT (kein Build in dieser Umgebung): Im dritten Fall ist der Widerruf
    widerlegt, die Ausschlussfolge gestützt und die Verweisung gestützt. -/
theorem knownAbsenceBarsWithdrawal :
    ((knownAbsence.rules.find? fun b => b.id == "third-party-withdrawal-permitted").map Branch.supported = some false) ∧
    ((knownAbsence.rules.find? fun b => b.id == "third-party-withdrawal-barred").map Branch.supported = some true) ∧
    ((knownAbsence.rules.find? fun b => b.id == "corresponding-application-applies").map Branch.supported = some true) := by
  decide

end Examples

def package : Package :=
  ⟨"community-disposition-without-consent", "Verfügung ohne Einwilligung (§ 1453 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.CommunityDispositionWithoutConsent
