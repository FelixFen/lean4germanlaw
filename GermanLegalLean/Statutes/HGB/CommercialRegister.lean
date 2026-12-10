import GermanLegalLean.Statutes.HGB.CommercialBusiness

namespace GermanLegalLean.HGB.CommercialRegister

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment Observation)

abbrev officialSource := "hgb.8.1.1.courts-keep-the-commercial-register-electronically"
abbrev protectedSource := "hgb.8.2.1.protected-commercial-register-designation"

structure Collection where
  id : String
  keeper : String
  statutoryRegister : Evidence := .unknown
  keptByCourt : Evidence := .unknown
  keptElectronically : Evidence := .unknown
  deriving Repr

inductive Designation where
  | protectedTitle | protectedAddition | referenceToOfficialSource | other | unknown | disputed
  deriving Repr

def Designation.protected : Designation → Guard
  | .protectedTitle | .protectedAddition => .top
  | .referenceToOfficialSource | .other => .bottom
  | .unknown => .fact "Verwendung von Handelsregister als Bezeichnung oder Zusatz" .unknown [protectedSource]
  | .disputed => .fact "Verwendung der Bezeichnung ist streitig" .disputed [protectedSource]

structure Distribution where
  collectionId : String
  introduced : Observation
  fallsWithinStatutoryDistribution : Evidence := .unknown
  designation : Designation := .unknown
  deriving Repr

structure Assessment where
  collection : Collection
  asOf : Moment
  pinnedVersionApplies : Evidence := .unknown
  distribution : Option Distribution := none
  deriving Repr

def Assessment.scope (a : Assessment) (source : String) : Guard := .all [
  .check "Die Datensammlung und die sie führende Stelle sind bezeichnet"
    (!a.collection.id.isEmpty && !a.collection.keeper.isEmpty),
  .fact "Die ausgewiesene HGB-Fassung ist am Stichtag anwendbar" a.pinnedVersionApplies [source]]

def Assessment.officialElectronicRegister (a : Assessment) : Guard := .all [
  a.scope officialSource,
  .fact "Die Datensammlung ist das gesetzliche Handelsregister" a.collection.statutoryRegister [officialSource],
  .fact "Das Handelsregister wird durch ein Gericht geführt" a.collection.keptByCourt [officialSource],
  .fact "Das Handelsregister wird elektronisch geführt" a.collection.keptElectronically [officialSource]]

def Assessment.designationProhibited (a : Assessment) : Guard := .all [
  a.scope protectedSource,
  .deny (.fact "Bei der bezeichneten Sammlung handelt es sich um das gesetzliche Handelsregister"
    a.collection.statutoryRegister [protectedSource]),
  match a.distribution with
  | some distribution =>
    if distribution.collectionId != a.collection.id then
      .fact "Nachweis des Inverkehrbringens derselben Datensammlung" .unknown [protectedSource]
    else .all [
      distribution.introduced.seen a.asOf "Die bezeichnete Datensammlung wurde in den Verkehr gebracht" [protectedSource],
      .fact "Die konkrete Bereitstellung ist als Inverkehrbringen erfasst"
        distribution.fallsWithinStatutoryDistribution [protectedSource],
      distribution.designation.protected]
  | none => .fact "Fallakte zum Inverkehrbringen und zur verwendeten Bezeichnung" .unknown [protectedSource]]

def Assessment.findings (a : Assessment) : List (Branch String) :=
  let subject := a.collection.id ++ " · " ++ a.collection.keeper
  let eventTime := a.asOf.tick?
  let official := a.officialElectronicRegister
  let designation := a.designationProhibited
  [⟨"court-kept-electronic-register", [officialSource], subject,
     "Das bezeichnete Handelsregister wird vom Gericht elektronisch geführt",
     official, if official.established then eventTime else none⟩,
   ⟨"protected-register-name-in-distribution", [protectedSource], subject,
     "Die andere Datensammlung darf unter dieser Bezeichnung oder mit diesem Zusatz nicht in den Verkehr gebracht werden",
     designation, if designation.established then eventTime else none⟩]

namespace Examples

open CommercialBusiness.Examples (evaluation)

def official : Assessment :=
  ⟨⟨"Gerichtliches Register H8","Registergericht",.yes,.yes,.yes⟩,evaluation,.yes,
    some ⟨"Gerichtliches Register H8",.occurred evaluation,.yes,.protectedTitle⟩⟩

def privateDistribution : Distribution :=
  ⟨"Datendienst H8",.occurred evaluation,.yes,.protectedAddition⟩

def privateCollection : Assessment :=
  ⟨⟨privateDistribution.collectionId,"Registerdaten GmbH",.no,.no,.yes⟩,evaluation,.yes,some privateDistribution⟩

def mereReference : Assessment :=
  { privateCollection with distribution := some { privateDistribution with designation := .referenceToOfficialSource } }
def absentDistribution : Assessment :=
  { privateCollection with distribution := some { privateDistribution with introduced := .absent } }
def wrongCollection : Assessment :=
  { privateCollection with distribution := some { privateDistribution with collectionId := "Anderer Datendienst" } }

theorem the_statutory_register_requires_a_court_and_electronic_operation :
    official.officialElectronicRegister.established ∧
    ({ official with collection := { official.collection with keptElectronically := .no } } :
      Assessment).officialElectronicRegister.established false ∧
    privateCollection.officialElectronicRegister.established false := by decide

theorem the_designation_prohibition_requires_distribution_of_the_other_collection :
    privateCollection.designationProhibited.established ∧
    official.designationProhibited.established false ∧
    mereReference.designationProhibited.established false ∧
    absentDistribution.designationProhibited.established false ∧
    !wrongCollection.designationProhibited.established ∧
    !wrongCollection.designationProhibited.established false := by decide

private def demo (id description : String) (a : Assessment) : PackageCase :=
  ⟨"hgb-commercial-register-" ++ id,description,a.findings,a.asOf.tick?,[],
    ["Die konkrete Einordnung der Bezeichnung und des Inverkehrbringens wird fallbezogen festgestellt."]⟩

def cases : List PackageCase := [
  demo "official-electronic" "Das gesetzliche Handelsregister wird durch das Registergericht elektronisch geführt." official,
  demo "official-paper-only" "Die Führungsform des gesetzlichen Registers ist als ausschließlich papiergebunden belegt."
    { official with collection := { official.collection with keptElectronically := .no } },
  demo "private-protected-name" "Ein privater Datendienst wird mit Handelsregister als Zusatz in den Verkehr gebracht." privateCollection,
  demo "reference-only" "Das angebotene Verzeichnis enthält einen Hinweis auf das amtliche Handelsregister. Der Hinweis ist als Quellenverweis eingeordnet." mereReference,
  demo "undistributed" "Eine nicht in den Verkehr gebrachte interne Datensammlung trägt die Bezeichnung." absentDistribution,
  demo "other-collection-record" "Der Nachweis zum Inverkehrbringen betrifft eine andere Sammlung." wrongCollection
]

end Examples

def package : Package := ⟨"commercial-register","Gerichtliche Registerführung und Bezeichnungsschutz nach § 8 HGB",Examples.cases⟩

end GermanLegalLean.HGB.CommercialRegister
