import GermanLegalLean.Statutes.BGB.LandEasements
import GermanLegalLean.Statutes.BGB.UsufructTransferAndSpecialCases

namespace GermanLegalLean.BGB.PersonalServitudeAndResidence

open PerformanceBreach (Occurrence Record)

abbrev isolatedUseSource := "bgb.1090.1.1.specific-land-use"
abbrev otherContentSource := "bgb.1090.1.1.other-easement-content"
abbrev easementAnalogySource := "bgb.1090.2.1.enumerated-corresponding-rules"
abbrev easementEffectsOpenSource := "bgb.1090.2.1.corresponding-effects-open"
abbrev doubtSource := "bgb.1091.1.personal-need-in-doubt"
abbrev noTransferSource := "bgb.1092.1.1.nontransferability"
abbrev exerciseSource := "bgb.1092.1.2.delegation-only-if-permitted"
abbrev corporateSource := "bgb.1092.2.1.corporate-transfer-analogy"
abbrev listedSource := "bgb.1092.3.1.listed-use-transferability"
abbrev noDivisionSource := "bgb.1092.3.2.no-splitting-bundle"
abbrev listedClaimSource := "bgb.1092.3.3.listed-use-claim-transferable"
abbrev listedEffectsSource := "bgb.1092.3.4.transfer-effects-analogy"
abbrev partialTransferEffectsOpenSource := "bgb.1092.3.4.effects-open-in-part"
abbrev residenceSource := "bgb.1093.1.1.exclusive-residential-use"
abbrev residenceAnalogySource := "bgb.1093.1.2.enumerated-usufruct-analogy"
abbrev residenceEffectsOpenSource := "bgb.1093.1.2.corresponding-effects-open"
abbrev familySource := "bgb.1093.2.1.family-admission"
abbrev requiredPersonsSource := "bgb.1093.2.1.necessary-service-and-care"
abbrev commonFacilitiesSource := "bgb.1093.3.1.common-facilities"

private def branch (id : String) (sources : List String) (subject outcome : String)
    (guard : Guard) (time : Option Tick := none) : Branch String :=
  ⟨"personal-servitude-" ++ id, sources, subject, outcome, guard, if guard.established then time else none⟩

private def observed (event : Occurrence) (atReview : Tick) (label : String) (refs : List String) : Guard :=
  .all [.check (label ++ " ist durch eine Ereigniskennung bestimmt") !event.name.isEmpty,
    event.observed atReview label refs]

structure Position where
  id : String
  land : Possession.Thing
  holder : String
  counterparty : String
  extent : String
  began : Occurrence
  asOf : Tick
  deriving Repr

def Position.identity (p : Position) (source : String) : Guard := .all [
  p.land.identified, p.land.isKind .land source,
  .check "Rechtsposition, betroffener Umfang und verschiedene Beteiligte sind identifiziert"
    (!p.id.isEmpty && !p.extent.isEmpty && !p.holder.isEmpty && !p.counterparty.isEmpty &&
      p.holder != p.counterparty)]

def Position.scope (p : Position) (atTime : Tick) (source : String) : Guard := .all [
  p.identity source, .check "Geprüfte Zeitmarke liegt spätestens bei der Bewertung" (atTime ≤ p.asOf),
  observed p.began atTime "Begründungsereignis dieser Rechtsposition" [source]]

inductive Foundation where
  | evaluated (effective : Evidence)
  | registry (facts : LandRegisterTransactions.AgreementFacts) (specificallyPersonal : Evidence)
  | unknown | disputed
  deriving Repr

def Foundation.scope (f : Foundation) (p : Position) (source : String) : Guard :=
  match f with
  | .evaluated e => .fact "Wirksame dingliche Bestellung gerade der beschränkten persönlichen Dienstbarkeit" e [source]
  | .registry facts specificallyPersonal =>
    .all [(LandRegisterTransactions.concurrenceRule facts).guard,
      .check "Einigung und Eintragung belasten dasselbe Grundstück mit der bezeichneten persönlichen Dienstbarkeit"
        (facts.operation == .burdenLand p.id && facts.matter.parcel == p.land.id &&
          facts.matter.holder == p.counterparty && facts.matter.other == p.holder && facts.matter.asOf == p.asOf),
      .fact "Bestellter Inhalt ist rechtlich gerade als beschränkte persönliche Dienstbarkeit bestimmt"
        specificallyPersonal [source],
      match facts.agreement.selected, facts.registration.selected with
      | some a, some entry =>
        let completed := if a.observation.atTime ≤ entry.observation.atTime then entry.observation else a.observation
        .check "Bestellung und der nachgewiesene Vollzug der Belastung sind derselbe Vorgang"
          (completed.name == p.began.name && completed.atTime == p.began.atTime)
      | _, _ => .fact "Vollzugsereignis der Bestellung ist bestimmt" .unknown [source]]
  | .unknown => .fact "Wirksame dingliche Bestellung der persönlichen Dienstbarkeit" .unknown [source]
  | .disputed => .fact "Wirksame dingliche Bestellung der persönlichen Dienstbarkeit" .disputed [source]

inductive OtherContent where
  | restrictActs (description : String) (validContent : Evidence)
  | excludeOwnershipPower (description : String) (validContent : Evidence)
  | outside | unknown | disputed
  deriving Repr

def OtherContent.scope (c : OtherContent) : Guard :=
  let checkContent (label description : String) (e : Evidence) := Guard.all [
    .check "Die konkrete Befugnis ist bezeichnet" !description.isEmpty,
    .fact label e [otherContentSource]]
  match c with
  | .restrictActs description e => checkContent "Vereinbart ist ein zulässiges Verbot konkret bezeichneter Handlungen" description e
  | .excludeOwnershipPower description e =>
    checkContent "Bezeichneter Ausschluss einer Eigentümerbefugnis ist als Inhalt einer Grunddienstbarkeit möglich" description e
  | .outside => .bottom
  | .unknown => .fact "Zulässige sonstige Befugnis als Inhalt einer Grunddienstbarkeit" .unknown [otherContentSource]
  | .disputed => .fact "Zulässige sonstige Befugnis als Inhalt einer Grunddienstbarkeit" .disputed [otherContentSource]

inductive Content where
  | specificUse (description : String) (legallyConfined : Evidence)
  | other (kind : OtherContent)
  | outside | unknown | disputed
  deriving Repr

def Content.use (c : Content) : Guard :=
  match c with
  | .specificUse description confined => .all [
    .check "Die einzelnen Benutzungsbeziehungen sind bezeichnet" !description.isEmpty,
    .fact "Benutzungsrecht am Grundstück ist auf einzelne Beziehungen beschränkt" confined [isolatedUseSource]]
  | .unknown => .fact "Beschränkter Benutzungsinhalt am Grundstück" .unknown [isolatedUseSource]
  | .disputed => .fact "Beschränkter Benutzungsinhalt am Grundstück" .disputed [isolatedUseSource]
  | _ => .bottom

def Content.otherPowers (c : Content) : Guard :=
  match c with
  | .other kind => kind.scope
  | .unknown => .fact "Sonstiger zulässiger Dienstbarkeitsinhalt" .unknown [otherContentSource]
  | .disputed => .fact "Sonstiger zulässiger Dienstbarkeitsinhalt" .disputed [otherContentSource]
  | _ => .bottom

structure PersonalRight where
  position : Position
  content : Content
  foundation : Foundation
  ends : Record UsufructEstablishmentAndDuties.RightEnd := {}
  deriving Repr

def PersonalRight.foundationAt (f : PersonalRight) (time : Tick) (source : String) : Guard := .all [
  f.position.scope time source, f.foundation.scope f.position source,
  .any [f.content.use, f.content.otherPowers]]

private def PersonalRight.endMatches (f : PersonalRight) (e : UsufructEstablishmentAndDuties.RightEnd)
    (time : Tick) (source : String) : Guard :=
  let p := f.position
  .all [
    observed e.occurrence time "Wirksame Beendigung genau dieser Dienstbarkeit" [source],
    .check "Beendigungsereignis ist dieser dinglichen Position und diesem Grundstück zugeordnet"
      (e.right == p.id && e.subject == p.land.id),
    if p.began.atTime < e.occurrence.atTime then .top
    else .fact "Rechtliche Reihenfolge von Bestellung und Beendigung ist geklärt" .unknown [source],
    .fact "Diese Dienstbarkeit ist durch den bezeichneten Vorgang rechtlich beendet" e.legallyEndsRight [source]]

def PersonalRight.endedAt (f : PersonalRight) (time : Tick) (source : String) : Guard :=
  f.ends.guard "Eigenständiges Ende der bezeichneten Dienstbarkeit" [source] (fun e => f.endMatches e time source)

def PersonalRight.atTime (f : PersonalRight) (time : Tick) (source : String) : Guard :=
  .all [f.foundationAt time source, .deny (f.endedAt time source)]

def PersonalRight.beforeEvent (f : PersonalRight) (atEvent : Occurrence) (source : String) : Guard :=
  let endBefore := f.ends.guard "Eigenständiges Ende vor dem bezeichneten Ereignis" [source] fun e =>
    let order :=
      if e.occurrence.atTime == atEvent.atTime then
        if e.occurrence.name == atEvent.name then .bottom
        else .fact "Ein eigenständiges Beendigungsereignis lag rechtlich vor dem gleich datierten Vorgang" .unknown [source]
      else .check "Das eigenständige Ende ging dem bezeichneten Ereignis voraus" (e.occurrence.atTime < atEvent.atTime)
    Guard.all [f.endMatches e atEvent.atTime source, order]
  .all [f.foundationAt atEvent.atTime source, .deny endBefore]

def contentRule (f : PersonalRight) (other : Bool) : Branch String :=
  let p := f.position
  let source := if other then otherContentSource else isolatedUseSource
  branch (if other then "established-other-content" else "established-specific-use") [source] p.id
    (if other then "Die bezeichnete sonstige Befugnis ist als beschränkte persönliche Dienstbarkeit bestellt."
    else "Die beschränkte persönliche Dienstbarkeit ist für die bezeichneten einzelnen Grundstücksnutzungen bestellt.")
    (.all [p.scope p.asOf source, f.foundation.scope p source,
      if other then f.content.otherPowers else f.content.use]) (some p.began.atTime)

def contentAllowedRule (f : PersonalRight) (other : Bool) : Branch String :=
  let source := if other then otherContentSource else isolatedUseSource
  branch (if other then "permissible-other-content" else "permissible-specific-use") [source] f.position.id
    "Der konkret bezeichnete Inhalt kann eine beschränkte persönliche Dienstbarkeit an diesem Grundstück bilden."
    (.all [f.position.identity source, if other then f.content.otherPowers else f.content.use])

structure NeedBasedExtent where
  right : PersonalRight
  interpretedExtent : String
  doubtAfterConstruction : Evidence := .unknown
  meetsPersonalNeed : Evidence := .unknown
  deriving Repr

def needBasedExtentRule (f : NeedBasedExtent) : Branch String :=
  let p := f.right.position
  branch "personal-need-defines-doubtful-extent" [doubtSource] p.id
    s!"Bei dem verbliebenen Auslegungszweifel bestimmt das persönliche Bedürfnis von {p.holder} den geprüften Umfang {f.interpretedExtent}."
    (.all [f.right.atTime p.asOf doubtSource, .check "Der zu beurteilende Umfang ist bezeichnet" !f.interpretedExtent.isEmpty,
      .fact "Ein tatsächlicher Zweifel über den Umfang bleibt nach Auslegung bestehen" f.doubtAfterConstruction [doubtSource],
      .fact "Bezeichneter Umfang entspricht dem konkreten persönlichen Bedürfnis" f.meetsPersonalNeed [doubtSource]])

structure ExerciseDelegation where
  right : PersonalRight
  delegates : String
  toPerson : String
  activity : String
  act : Occurrence
  concernsOnlyExercise : Evidence := .unknown
  legallyPermitted : Evidence := .unknown
  deriving Repr

def exerciseDelegationRule (f : ExerciseDelegation) (barred : Bool) : Branch String :=
  let p := f.right.position
  let permission := Guard.fact "Überlassung der genau bezeichneten Ausübung ist gestattet" f.legallyPermitted [exerciseSource]
  branch (if barred then "exercise-delegation-barred" else "exercise-delegation-allowed") [exerciseSource] p.id
    (if barred then "Die begehrte Ausübungsüberlassung ist mangels Gestattung gesperrt."
    else s!"{p.holder} darf {f.toPerson} die bezeichnete Ausübung der Dienstbarkeit überlassen.")
    (.all [f.right.atTime f.act.atTime exerciseSource,
      observed f.act p.asOf "Bezeichneter Vorgang der Ausübungsüberlassung" [exerciseSource],
      .check "Berechtigter und andere Person sind bestimmt" (f.delegates == p.holder && !f.toPerson.isEmpty &&
        f.toPerson != p.holder && !f.activity.isEmpty),
      .fact "Geprüft ist nur die Ausübung gerade dieser Dienstbarkeit im bezeichneten Umfang"
        f.concernsOnlyExercise [exerciseSource], if barred then .deny permission else permission])

structure GrantClaim where
  position : Position
  grantClaimExists : Evidence := .unknown
  plannedContent : Content
  deriving Repr

inductive Interest where
  | right (right : PersonalRight)
  | claim (claim : GrantClaim)
  deriving Repr

def Interest.position : Interest → Position
  | .right f => f.position
  | .claim f => f.position

def Interest.isRight : Interest → Bool
  | .right _ => true
  | .claim _ => false

def Interest.scoped (f : Interest) (time : Tick) (source : String) : Guard :=
  match f with
  | .right r => r.atTime time source
  | .claim c => .all [c.position.scope time source, .any [c.plannedContent.use, c.plannedContent.otherPowers],
    .fact "Bestand des Anspruchs auf Einräumung gerade dieser Dienstbarkeit zum geprüften Zeitpunkt ist belegt"
      c.grantClaimExists [source]]

def Interest.content : Interest → Content
  | .right r => r.content
  | .claim c => c.plannedContent

inductive RenewableEnergy where
  | hydropower | wind | solar | geothermal | environmentalHeat | biomass
  deriving Repr

inductive HydrogenUse where
  | electrochemicalProduction | electricityFromHydrogen
  deriving Repr

inductive NetworkMedium where
  | electricity | gas | districtHeating | water | wastewater | oil | rawMaterials
  deriving Repr

inductive RailUse where
  | tram | railway
  deriving Repr

inductive UseCategory where
  | renewables (kind : RenewableEnergy)
  | hydrogen (kind : HydrogenUse)
  | transmission (medium : NetworkMedium)
  | directlyServingFacility (medium : NetworkMedium) (servesDirectly : Evidence)
  | telecommunications
  | productTransport (betweenOperatingSites : Evidence)
  | rail (kind : RailUse)
  | outside | unknown | disputed
  deriving Repr

abbrev renewableSource := "bgb.1092.3.1.1.renewable-infrastructure"
abbrev hydrogenSource := "bgb.1092.3.1.2.hydrogen-infrastructure"
abbrev transmissionSource := "bgb.1092.3.1.3.transmission-infrastructure"
abbrev connectedFacilitySource := "bgb.1092.3.1.3.directly-serving-installations"
abbrev telecommunicationsSource := "bgb.1092.3.1.4.telecommunications-infrastructure"
abbrev productsSource := "bgb.1092.3.1.5.product-transport-infrastructure"
abbrev railSource := "bgb.1092.3.1.6.rail-infrastructure"

def UseCategory.basis : UseCategory → List String × Guard
  | .renewables _ => ([renewableSource], .top)
  | .hydrogen _ => ([hydrogenSource], .top)
  | .transmission _ => ([transmissionSource], .top)
  | .directlyServingFacility _ e => ([connectedFacilitySource],
      .fact "Zugehörige Anlage dient der bezeichneten Fortleitung unmittelbar" e [connectedFacilitySource])
  | .telecommunications => ([telecommunicationsSource], .top)
  | .productTransport e => ([productsSource],
      .fact "Anlage dient dem Produkttransport zwischen Betriebsstätten eines oder mehrerer privater oder öffentlicher Unternehmen" e [productsSource])
  | .rail _ => ([railSource], .top)
  | .outside => ([], .bottom)
  | .unknown => ([], .fact "Nutzungsbefugnis fällt in den Katalog des § 1092 Abs. 3 Satz 1" .unknown [listedSource])
  | .disputed => ([], .fact "Nutzungsbefugnis fällt in den Katalog des § 1092 Abs. 3 Satz 1" .disputed [listedSource])

def UseCategory.key : UseCategory → String
  | .renewables _ => "renewables" | .hydrogen _ => "hydrogen" | .transmission _ => "transmission"
  | .directlyServingFacility _ _ => "connected-facility" | .telecommunications => "telecommunications"
  | .productTransport _ => "product-transport" | .rail _ => "rail"
  | .outside => "outside" | .unknown => "unknown" | .disputed => "disputed"

structure ListedUse where
  facility : String
  rightOrClaim : String
  parcel : String
  category : UseCategory
  allowsThisFacility : Evidence := .unknown
  deriving Repr

def ListedUse.scope (f : ListedUse) (i : Interest) : Guard :=
  let p := i.position
  let (refs, category) := f.category.basis
  .all [i.content.use, category,
    .check "Anlage und deren Benutzungsbefugnis betreffen genau das bezeichnete Recht und Grundstück"
      (!f.facility.isEmpty && f.rightOrClaim == p.id && f.parcel == p.land.id),
    .fact "Umfang der konkreten Dienstbarkeit erlaubt die Grundstücksnutzung für genau diese Anlage"
      f.allowsThisFacility (listedSource :: refs)]

def transferableForListedUse (i : Interest) (holderKind : UsufructTransferAndSpecialCases.HolderKind)
    (f : ListedUse) : Branch String :=
  let p := i.position
  let source := if i.isRight then listedSource else listedClaimSource
  branch ((if i.isRight then "listed-use-right-transferable-" else "listed-use-grant-claim-transferable-") ++ f.category.key)
    (source :: f.category.basis.1) p.id
    (if i.isRight then "Die Dienstbarkeit für die bezeichnete gesetzlich erfasste Grundstücksnutzung ist übertragbar."
     else "Der Anspruch auf Einräumung der Dienstbarkeit für die bezeichnete gesetzlich erfasste Nutzung ist übertragbar.")
    (.all [i.scoped p.asOf source, f.scope i,
      .fact "Aktueller Inhaber ist juristische Person oder rechtsfähige Personengesellschaft" holderKind.eligible [source]])

inductive DispositionExtent where
  | wholeBundle | splitByPowers | otherPartialExtent | unknown | disputed
  deriving Repr

def DispositionExtent.whole : DispositionExtent → Evidence
  | .wholeBundle => .yes | .splitByPowers => .no | .otherPartialExtent | .unknown => .unknown | .disputed => .disputed

def DispositionExtent.dividesPowers : DispositionExtent → Evidence
  | .splitByPowers => .yes | .wholeBundle | .otherPartialExtent => .no | .unknown => .unknown | .disputed => .disputed

inductive TransferRoute where
  | ordinary
  | corporate (mechanism : UsufructTransferAndSpecialCases.TransitionMechanism)
  | listed (use : ListedUse)
  | elsewhere | unknown | disputed
  deriving Repr

structure Transfer where
  interest : Interest
  holderKind : UsufructTransferAndSpecialCases.HolderKind
  acquirer : String
  occurred : Occurrence
  route : TransferRoute
  extent : DispositionExtent := .unknown
  transferRequirementsMet : Evidence := .unknown
  deriving Repr

def Transfer.base (f : Transfer) (source : String) : Guard :=
  let before := match f.interest with
    | .right r => r.beforeEvent f.occurred source
    | .claim _ => f.interest.scoped f.occurred.atTime source
  .all [before, observed f.occurred f.interest.position.asOf "Bezeichneter Übertragungsvorgang" [source],
    .check "Erwerber und bisheriger Inhaber der geprüften Position sind verschiedene bezeichnete Personen"
      (!f.acquirer.isEmpty && f.acquirer != f.interest.position.holder)]

private def correspondingInterest (i : Interest) : UsufructTransferAndSpecialCases.Interest :=
  let p := i.position
  match i with
  | .right _ => .right ⟨p.id, p.land, p.counterparty, p.holder, p.asOf, p.began, .yes, { closed := .yes }⟩
  | .claim c => .claim ⟨p.id, p.land, p.counterparty, p.holder, p.began, p.asOf, c.grantClaimExists⟩

/-- Nur die Belegtexte einer auf dieselbe Position angewendeten Analogie werden angepasst. -/
def personalAnalogyLabels : Guard → Guard
  | .atom p =>
    let subject := p.label.replace "Nießbrauchsverhältnis" "Verhältnis aus der Dienstbarkeit"
    let subject := subject.replace "Nießbrauchs" "Rechts aus der Dienstbarkeit"
    .atom { p with label := subject.replace "Nießbrauch" "persönliche Dienstbarkeit" }
  | .constant b => .constant b
  | .neg condition => .neg (personalAnalogyLabels condition)
  | .conj a b => .conj (personalAnalogyLabels a) (personalAnalogyLabels b)
  | .disj a b => .disj (personalAnalogyLabels a) (personalAnalogyLabels b)

theorem personalAnalogyLabels_preserves_support (g : Guard) (positive : Bool) :
    (personalAnalogyLabels g).established positive = g.established positive := by
  induction g generalizing positive with
  | atom p => rfl
  | constant b => rfl
  | neg g ih => exact ih (!positive)
  | conj a b iha ihb => cases positive <;> simp [personalAnalogyLabels, Guard.established, iha, ihb]
  | disj a b iha ihb => cases positive <;> simp [personalAnalogyLabels, Guard.established, iha, ihb]

def Transfer.corporate (f : Transfer) : Guard :=
  match f.route with
  | .corporate mechanism =>
    let adapted : UsufructTransferAndSpecialCases.Transition :=
      ⟨correspondingInterest f.interest, f.holderKind, f.acquirer, f.occurred, mechanism, f.transferRequirementsMet⟩
    .all [f.base corporateSource, personalAnalogyLabels adapted.effective]
  | .unknown => .fact "Konkreter Übergangsweg nach § 1092 Abs. 2" .unknown [corporateSource]
  | .disputed => .fact "Konkreter Übergangsweg nach § 1092 Abs. 2" .disputed [corporateSource]
  | _ => .bottom

def Transfer.listedScope (f : Transfer) : Guard :=
  let source := if f.interest.isRight then listedSource else listedClaimSource
  match f.route with
  | .listed use => .all [f.base source, use.scope f.interest,
    .fact "Aktueller Inhaber ist juristische Person oder rechtsfähige Personengesellschaft" f.holderKind.eligible [source]]
  | .unknown => .fact "Gesetzlicher Übertragungsweg für gelistete Nutzungen" .unknown [source]
  | .disputed => .fact "Gesetzlicher Übertragungsweg für gelistete Nutzungen" .disputed [source]
  | _ => .bottom

def Transfer.listed (f : Transfer) : Guard := .all [f.listedScope,
  if f.interest.isRight then
    .fact "Übertragung betrifft das ganze Bündel der bezeichneten Befugnisse" f.extent.whole [noDivisionSource]
  else
    .fact "Die Übertragung des gesamten konkret abgegrenzten Anspruchs ist Gegenstand der Prüfung"
      (match f.extent with | .wholeBundle => .yes | .disputed => .disputed | _ => .unknown) [listedClaimSource],
  .fact "Für die konkret bezeichnete Rechtsposition sind alle einschlägigen Übertragungsakte wirksam vollzogen"
    f.transferRequirementsMet [listedSource]]

def Transfer.effective (f : Transfer) : Guard := .any [f.corporate, f.listed]

def transferRule (f : Transfer) (corporate : Bool) : Branch String :=
  let p := f.interest.position
  let source := if corporate then corporateSource else if f.interest.isRight then listedSource else listedClaimSource
  branch (if corporate then "transferred-in-corporate-route" else "listed-use-actually-transferred") [source] p.id
    s!"Die bezeichnete {if f.interest.isRight then "Dienstbarkeit" else "Anspruchsposition"} geht im geprüften Weg auf {f.acquirer} über."
    (if corporate then f.corporate else f.listed) (some f.occurred.atTime)

def noTransferRule (f : Transfer) : Branch String :=
  let p := f.interest.position
  let ordinary := match f.route with
    | .ordinary => Guard.top | .unknown => .fact "Übertragungsweg" .unknown [noTransferSource]
    | .disputed => .fact "Übertragungsweg" .disputed [noTransferSource] | _ => .bottom
  branch "not-transferable-in-ordinary-route" [noTransferSource] p.id
    "Die persönliche Dienstbarkeit ist in diesem gewöhnlichen Übertragungsweg unübertragbar."
    (.all [f.base noTransferSource, .check "Gegenstand ist die bestehende dingliche Dienstbarkeit" f.interest.isRight, ordinary])

def noDivisionRule (f : Transfer) : Branch String :=
  branch "no-division-by-powers" [noDivisionSource] f.interest.position.id
    "Das besondere Übertragungsrecht gestattet keine Aufspaltung der Dienstbarkeit nach ihren Befugnissen."
    (.all [f.listedScope, .check "Geprüft wird die dingliche Dienstbarkeit" f.interest.isRight,
      .fact "Der Vorgang soll die Dienstbarkeit nach ihren Befugnissen teilen" f.extent.dividesPowers [noDivisionSource]])

inductive EncumbranceBasis where
  | corporate | listed (use : ListedUse)
  | other | unknown | disputed
  deriving Repr

structure EncumbranceAttempt where
  interest : Interest
  holderKind : UsufructTransferAndSpecialCases.HolderKind
  sought : UsufructTransferAndSpecialCases.EncumbranceRequest
  attempted : Occurrence
  basis : EncumbranceBasis
  actualReliance : Evidence := .unknown
  deriving Repr

def EncumbranceAttempt.assessed (f : EncumbranceAttempt) : String × Guard :=
  let p := f.interest.position
  let source := match f.basis with | .corporate => corporateSource | _ => listedEffectsSource
  (source, .all [f.interest.scoped f.attempted.atTime source,
    observed f.attempted p.asOf "Geprüfter Zugriff auf die bezeichnete Position" [source],
    .fact "Bisheriger Inhaber fällt in die persönlich begünstigte Inhabergruppe" f.holderKind.eligible [source],
    .fact "Der Zugriff soll auf der konkret bezeichneten gesetzlichen Übertragbarkeit beruhen" f.actualReliance [source],
    match f.basis with
    | .corporate => .top
    | .listed use => use.scope f.interest
    | .other => .bottom
    | .unknown => .fact "Gesetzliche Grundlage des Zugriffs" .unknown [source]
    | .disputed => .fact "Gesetzliche Grundlage des Zugriffs" .disputed [source]])

def noEncumbranceUnderTransferRule (f : EncumbranceAttempt) : Branch String :=
  let (source, scope) := f.assessed
  branch ("no-encumbrance-" ++ f.sought.id) [source] f.interest.position.id
    s!"Die bezeichnete Sonderübertragbarkeit eröffnet für diese Position keine {f.sought.label} entsprechend § 1059b."
    scope (some f.attempted.atTime)

def Transfer.effectsSource (f : Transfer) : String :=
  match f.route with | .corporate _ => corporateSource | _ => listedEffectsSource

structure OwnerRelation where
  relation : UsufructTransferAndSpecialCases.ExistingOwnerRelation
  parcel : String
  correspondingRelationToActualOwner : Evidence := .unknown
  deriving Repr

def OwnerRelation.scope (r : OwnerRelation) (f : Transfer) : Guard :=
  let p := f.interest.position
  let e := r.relation
  let source := f.effectsSource
  .all [f.effective,
    .check "Bestehendes Recht oder bestehende Pflicht ist derselben Position, demselben Grundstück und den bisherigen Parteien zugeordnet"
      (!e.id.isEmpty && e.interest == p.id && e.counterparty == p.counterparty && e.previous == p.holder && r.parcel == p.land.id),
    .fact "Position bestand beim Übergang" e.positionExists [source],
    .fact "Die Position gehört inhaltlich zum konkreten Verhältnis aus der Dienstbarkeit"
      e.pertainsToThisUsufructRelationship [source],
    .fact "Konkrete Beziehung ist eine für § 1059c entsprechend zu behandelnde Position gegenüber dem Eigentümer"
      r.correspondingRelationToActualOwner [source]]

def ownerRelationTransitionRule (f : Transfer) (r : OwnerRelation) : Branch String :=
  branch "owner-relation-continues-for-acquirer" [f.effectsSource] r.relation.id
    s!"{f.acquirer} tritt gegenüber {r.relation.counterparty} für das bezeichnete Recht oder die bezeichnete Pflicht an die Stelle des bisherigen Berechtigten."
    (r.scope f) (some f.occurred.atTime)

structure OwnerAgreement where
  relation : OwnerRelation
  made : Occurrence
  betweenFormerParties : Evidence := .unknown
  aboutThisPosition : Evidence := .unknown
  deriving Repr

def agreementFollowsRule (f : Transfer) (a : OwnerAgreement) : Branch String :=
  let source := f.effectsSource
  branch "agreement-follows-owner-relation" [source] a.relation.relation.id
    s!"Die einschlägige Vereinbarung wirkt in Bezug auf die konkret bezeichnete Position für und gegen {f.acquirer}."
    (.all [a.relation.scope f, observed a.made f.occurred.atTime "Abschluss der Vereinbarung der bisherigen Parteien" [source],
      .fact "Die Vereinbarung wurde zwischen bisherigem Berechtigten und Eigentümer getroffen"
        a.betweenFormerParties [source],
      .fact "Sie betrifft das konkret bezeichnete fortwirkende Recht oder die entsprechende Pflicht"
        a.aboutThisPosition [source]]) (some f.occurred.atTime)

structure CompensationRequest where
  claimant : String
  parcel : String
  asOwnerOrOtherRemHolder : Evidence := .unknown
  fromTransferItself : Evidence := .unknown
  deriving Repr

def noTransferCompensationRule (f : Transfer) (c : CompensationRequest) : Branch String :=
  let source := f.effectsSource
  branch "transfer-itself-no-compensation" [source] f.interest.position.id
    s!"Der Übergang als solcher begründet für {c.claimant} entsprechend § 1059c Abs. 2 keinen Entschädigungsanspruch."
    (.all [f.effective,
      .check "Anspruchsteller und Grundstück sind identifiziert" (!c.claimant.isEmpty && c.parcel == f.interest.position.land.id),
      .fact "Anspruchsteller ist zu diesem Zeitpunkt Eigentümer oder sonstiger dinglich Berechtigter am belasteten Grundstück"
        c.asOwnerOrOtherRemHolder [source],
      .fact "Die Forderung wird gerade auf den Übergang oder die Übertragung als solchen gestützt"
        c.fromTransferItself [source]])

structure Letting where
  contract : String
  parcel : String
  outgoing : String
  tenantOrLessee : String
  signed : Occurrence
  kind : UsufructTransferAndSpecialCases.TenantRelationKind
  effectiveAndBeyondDuration : Evidence := .unknown
  transferWithin1059d : Evidence := .unknown
  deriving Repr

def Letting.scope (f : Letting) (t : Transfer) : Guard :=
  let p := t.interest.position
  let source := t.effectsSource
  .all [t.effective, observed f.signed t.occurred.atTime "Abschluss der Miete oder Pacht" [source],
    .check "Ausgangsberechtigter hat das konkret belastete Grundstück einem anderen überlassen"
      (!f.contract.isEmpty && f.parcel == p.land.id && f.outgoing == p.holder &&
        !f.tenantOrLessee.isEmpty && f.tenantOrLessee != f.outgoing),
    .fact "Zur Prüfung steht ein Miet- oder Pachtvertrag" f.kind.qualifies [source],
    .fact "Der wirksame Miet- oder Pachtvertrag überdauert das bezeichnete dingliche Recht"
      f.effectiveAndBeyondDuration [source],
    .fact "Vorgang und bestehende Vermietungsposition sind für die Analogie des § 1059d rechtlich zugeordnet"
      f.transferWithin1059d [source]]

def lettingReferenceRule (t : Transfer) (l : Letting) (specificEffectOpen : Bool) : Branch String :=
  let source := if specificEffectOpen then partialTransferEffectsOpenSource else t.effectsSource
  branch (if specificEffectOpen then "specific-letting-effects-open" else "letting-reference") [source] l.contract
    (if specificEffectOpen then "Die materiellen Rechtsfolgen der verwiesenen Mietvorschriften sind für diesen Sachverhalt einzeln zu bestimmen."
    else "Für den überdauernden Miet- oder Pachtvertrag gelten §§ 566–566e, 567a und 567b entsprechend.")
    (.all [l.scope t, if specificEffectOpen then
      .fact "Einzelvoraussetzungen für Eintritt, Sicherheiten oder Fortwirkung der Zahlungen" .unknown [source]
     else .top]) (some t.occurred.atTime)

inductive EasementReference where
  | considerateExercise1020 | maintenance1021 | structures1022 | relocation1023
  | equitableUse1024 | servientDivision1026 | protection1027 | limitation1028
  | possessoryProtection1029 | holderEnd1061
  deriving BEq, Repr

def EasementReference.paragraph : EasementReference → String
  | .considerateExercise1020 => "1020" | .maintenance1021 => "1021" | .structures1022 => "1022"
  | .relocation1023 => "1023" | .equitableUse1024 => "1024" | .servientDivision1026 => "1026"
  | .protection1027 => "1027" | .limitation1028 => "1028" | .possessoryProtection1029 => "1029" | .holderEnd1061 => "1061"

def easementReferences : List EasementReference := [
  .considerateExercise1020, .maintenance1021, .structures1022, .relocation1023, .equitableUse1024,
  .servientDivision1026, .protection1027, .limitation1028, .possessoryProtection1029, .holderEnd1061]

def easementReferenceRule (f : PersonalRight) (r : EasementReference) : Branch String :=
  let source := easementAnalogySource
  branch ("reference-" ++ r.paragraph) [source] f.position.id
    s!"§ {r.paragraph} gilt für die bezeichnete beschränkte persönliche Dienstbarkeit entsprechend."
    (f.foundationAt f.position.asOf source)

def unresolvedEasementEffectRule (f : PersonalRight) (r : EasementReference) : Branch String :=
  let source := easementEffectsOpenSource
  branch ("specific-effect-open-" ++ r.paragraph) [source] f.position.id
    s!"Einzelne weitere Voraussetzungen oder Rechtsfolgen aus § {r.paragraph} benötigen eine gesonderte Zuordnung."
    (.all [(easementReferenceRule f r).guard,
      .fact "Konkrete Übertragung der einschlägigen Voraussetzungen auf die persönliche Dienstbarkeit" .unknown [source]])

def equitableUseRule (f : PersonalRight) (c : LandEasements.ConcurrentUse) : Branch String :=
  let p := f.position
  let source := easementAnalogySource
  let eligible := match c.kind with
    | .easement | .otherRightOfUse => Evidence.yes
    | .outside => .no | .unknown => .unknown | .disputed => .disputed
  let rank := match c.ranking with
    | .same => Evidence.yes | .different => .no | .unknown => .unknown | .disputed => .disputed
  branch "equitable-use-with-competing-right" [source] p.id
    s!"{c.requester} kann entsprechend § 1024 eine den Interessen aller Berechtigten nach billigem Ermessen entsprechende Regelung beanspruchen."
    (.all [f.atTime p.asOf source,
      .check "Zweites Recht besteht am selben Grundstück und ist unterscheidbar"
        (p.land.id == c.otherParcel && !c.otherRight.isEmpty && p.id != c.otherRight),
      .check "Antragsteller ist einer der Berechtigten"
        (!c.otherHolder.isEmpty && (c.requester == p.holder || c.requester == c.otherHolder)),
      .fact "Das zweite Recht ist eine Dienstbarkeit oder ein sonstiges Nutzungsrecht" eligible [source],
      .fact "Konkret bezeichnetes anderes Recht besteht im maßgeblichen Zeitpunkt" c.rightInForce [source],
      .fact "Beide Rechte können nebeneinander nicht oder nicht vollständig ausgeübt werden" c.cannotFullyCoexist [source],
      .fact "Gleicher Rang der beiden konkreten Rechte" rank [source]])

structure HolderEnd where
  right : PersonalRight
  person : String
  kind : UsufructTransferAndSpecialCases.HolderKind
  occurrence : Occurrence
  legallyDiedOrEnded : Evidence := .unknown
  succession : Record Transfer := {}
  deriving Repr

def HolderEnd.transferredByEnd (f : HolderEnd) : Guard :=
  let source := easementAnalogySource
  let p := f.right.position
  f.succession.guard "Nachfolge betrifft diese Dienstbarkeit vor oder beim Inhaberereignis" [source] fun t =>
    let used := t.interest.position
    .all [t.effective,
      .check "Tatsächlich übergegangene Dienstbarkeit ist dieselbe Rechtsposition des bisherigen Berechtigten"
        (t.interest.isRight && used.id == p.id && used.land.id == p.land.id && used.holder == p.holder &&
          used.counterparty == p.counterparty && used.extent == p.extent && used.asOf == p.asOf),
      if t.occurred.atTime == f.occurrence.atTime then
        .fact "Übergang und Ende sind demselben rechtlichen Ereignis zugeordnet"
          (if t.occurred.name == f.occurrence.name then .yes else .unknown) [source]
      else .check "Übergang war beim rechtlichen Ende bereits vollzogen" (t.occurred.atTime < f.occurrence.atTime)]

def holderEndRule (f : HolderEnd) (entity : Bool) : Branch String :=
  let p := f.right.position
  let source := easementAnalogySource
  branch (if entity then "ends-with-terminated-rightsholder" else "ends-with-deceased-rightsholder") [source] p.id
    (if entity then "Die konkret bezeichnete Dienstbarkeit erlischt entsprechend § 1061 mit dem rechtlichen Ende ihres Rechtsträgers."
     else "Die Dienstbarkeit erlischt entsprechend § 1061 mit dem Tod der berechtigten natürlichen Person.")
    (.all [f.right.beforeEvent f.occurrence source,
      observed f.occurrence p.asOf "Tod oder rechtliches Ende des bezeichneten Inhabers" [source],
      .check "Ereignis betrifft gerade den Inhaber dieser Dienstbarkeit" (f.person == p.holder),
      .fact "Bisheriger Inhaber gehört zur für diesen Erlöschenszweig maßgeblichen Gruppe"
        (if entity then f.kind.eligible else f.kind.assessed .naturalPerson) [source],
      .fact "Tod oder rechtliches Ende dieser Person ist rechtlich festgestellt" f.legallyDiedOrEnded [source],
      if entity then .deny f.transferredByEnd else .top]) (some f.occurrence.atTime)

inductive BuildingPart where
  | whole (building : String)
  | part (building extent : String)
  | unknown | disputed
  deriving BEq, Repr

def BuildingPart.identity (a : BuildingPart) (source : String) : Guard :=
  match a with
  | .whole name => .check "Gesamtes zu Wohnzwecken bezeichnetes Gebäude ist bestimmt" !name.isEmpty
  | .part building extent => .check "Gebäude und abgrenzbarer Teil sind bestimmt" (!building.isEmpty && !extent.isEmpty)
  | .unknown => .fact "Gebäude und gegebenenfalls erfasster Teil" .unknown [source]
  | .disputed => .fact "Gebäude und gegebenenfalls erfasster Teil" .disputed [source]

def BuildingPart.building : BuildingPart → Option String
  | .whole b | .part b _ => some b | _ => none

def BuildingPart.partOnly : BuildingPart → Evidence
  | .whole _ => .no | .part _ _ => .yes | .unknown => .unknown | .disputed => .disputed

structure ResidentialExtent where
  right : String
  parcel : String
  registeredExtent : String
  area : BuildingPart
  belongsToThisTitle : Evidence := .unknown
  deriving Repr

structure Residence where
  right : PersonalRight
  area : BuildingPart
  apartmentUse : Evidence := .unknown
  ownerExcludedFromArea : Evidence := .unknown
  buildingOnThisParcel : Evidence := .unknown
  confirmedExtent : Option ResidentialExtent := none
  deriving Repr

def Residence.content (f : Residence) (source : String) : Guard :=
  let p := f.right.position
  .all [p.identity source, f.right.content.use, f.area.identity source,
    .fact "Gebäude oder der bezeichnete Teil gehört zum konkret belasteten Grundstück" f.buildingOnThisParcel [source],
    match f.confirmedExtent with
    | none => .fact "Gebäude oder Teil ist der konkret bezeichneten Bestellung rechtlich zugeordnet" .unknown [source]
    | some a => .all [
        .check "Beleg zum Wohnbereich bezeichnet dasselbe Recht, Grundstück und denselben Bestellungsumfang"
          (a.right == p.id && a.parcel == p.land.id && a.registeredExtent == p.extent),
        .check "Beleg bezeichnet das geprüfte Gebäude und den geprüften Teil" (a.area == f.area),
        .fact "Diese Bestellung erfasst genau den zugeordneten Wohnbereich" a.belongsToThisTitle [source]],
    .fact "Der bezeichnete Bereich dient nach der Bestellung als Wohnung" f.apartmentUse [source],
    .fact "Eigentümer ist von der Wohnnutzung des bezeichneten Bereichs ausgeschlossen" f.ownerExcludedFromArea [source]]

def Residence.foundationAt (f : Residence) (time : Tick) (source : String) : Guard :=
  .all [f.content source, f.right.position.scope time source, f.right.foundation.scope f.right.position source]

def Residence.atTime (f : Residence) (time : Tick) (source : String) : Guard :=
  .all [f.foundationAt time source, .deny (f.right.endedAt time source)]

def Residence.beforeEvent (f : Residence) (occasion : Occurrence) (source : String) : Guard :=
  .all [f.content source, f.right.beforeEvent occasion source]

def residentialRightRule (f : Residence) : Branch String :=
  let p := f.right.position
  branch "established-exclusive-residential-right" [residenceSource] p.id
    "Das Wohnungsrecht ist als beschränkte persönliche Dienstbarkeit für den bezeichneten Wohnbereich unter Ausschluss des Eigentümers bestellt."
    (f.foundationAt p.asOf residenceSource) (some p.began.atTime)

def residenceAllowedRule (f : Residence) : Branch String :=
  branch "permissible-exclusive-residential-use" [residenceSource] f.right.position.id
    "Die Nutzung des bezeichneten Wohnbereichs unter Ausschluss des Eigentümers kann Inhalt eines Wohnungsrechts sein."
    (f.content residenceSource)

inductive HouseholdRole where
  | family (belongsToFamily : Evidence)
  | customaryService (necessary : Evidence)
  | care (necessary : Evidence)
  | outside | unknown | disputed
  deriving Repr

structure Admission where
  residence : Residence
  byHolder : String
  person : String
  area : String
  requested : Occurrence
  role : HouseholdRole
  deriving Repr

def admissionRule (f : Admission) (requiredPerson : Bool) : Branch String :=
  let p := f.residence.right.position
  let source := if requiredPerson then requiredPersonsSource else familySource
  let identity := match f.role with
    | .family e => if requiredPerson then .bottom else .fact "Person gehört zur Familie des Berechtigten" e [source]
    | .customaryService e => if requiredPerson then .fact "Person ist zur standesmäßigen Bedienung in dieser Wohnung erforderlich" e [source] else .bottom
    | .care e => if requiredPerson then .fact "Person ist zur Pflege in dieser Wohnung erforderlich" e [source] else .bottom
    | .outside => .bottom
    | .unknown => .fact "Person gehört zur gesetzlich erfassten Gruppe" .unknown [source]
    | .disputed => .fact "Person gehört zur gesetzlich erfassten Gruppe" .disputed [source]
  branch (if requiredPerson then "admit-required-service-or-care" else "admit-family-member") [source] p.id
    s!"{p.holder} ist befugt, {f.person} in den bezeichneten Wohnbereich aufzunehmen."
    (.all [f.residence.atTime f.requested.atTime source,
      observed f.requested p.asOf "Bezeichnetes Aufnahmebegehren" [source],
      .check "Berechtigter und aufzunehmende Person sind für denselben Wohnbereich bestimmt"
        (f.byHolder == p.holder && !f.person.isEmpty && f.byHolder != f.person && f.area == p.extent), identity])

structure CommonFacility where
  residence : Residence
  facility : String
  building : String
  requester : String
  intendedForJointUseByResidents : Evidence := .unknown
  deriving Repr

def commonFacilityRule (f : CommonFacility) : Branch String :=
  let p := f.residence.right.position
  let source := commonFacilitiesSource
  branch "joint-use-of-designated-common-facility" [source] f.facility
    s!"{p.holder} darf die bezeichnete gemeinschaftliche Anlage oder Einrichtung mitbenutzen."
    (.all [f.residence.atTime p.asOf source,
      .fact "Wohnungsrecht ist auf einen Teil des Gebäudes beschränkt" f.residence.area.partOnly [source],
      match f.residence.area.building with
      | some building => .check "Gemeinschaftliche Einrichtung gehört zum konkret betroffenen Gebäude"
          (building == f.building)
      | none => .fact "Gebäudebezug der Anlage oder Einrichtung" .unknown [source],
      .check "Anlage und berechtigte Person sind konkret bezeichnet" (!f.facility.isEmpty && f.requester == p.holder),
      .fact "Anlage oder Einrichtung ist zum gemeinschaftlichen Gebrauch der Bewohner bestimmt"
        f.intendedForJointUseByResidents [source]])

inductive ResidenceReference where
  | accessory1031 | inventory1034 | possession1036 | alterations1037Para1
  | maintenance1041 | notice1042 | ownerRepair1044 | expenses1049 | wear1050
  | limitation1057 | releaseAccessory1062
  deriving BEq, Repr

def ResidenceReference.pinpoint : ResidenceReference → String
  | .accessory1031 => "1031" | .inventory1034 => "1034" | .possession1036 => "1036"
  | .alterations1037Para1 => "1037 Abs. 1" | .maintenance1041 => "1041" | .notice1042 => "1042"
  | .ownerRepair1044 => "1044" | .expenses1049 => "1049" | .wear1050 => "1050"
  | .limitation1057 => "1057" | .releaseAccessory1062 => "1062"

def ResidenceReference.key (r : ResidenceReference) : String :=
  if r == .alterations1037Para1 then "1037-1" else r.pinpoint

def residenceReferences : List ResidenceReference := [
  .accessory1031, .inventory1034, .possession1036, .alterations1037Para1, .maintenance1041,
  .notice1042, .ownerRepair1044, .expenses1049, .wear1050, .limitation1057, .releaseAccessory1062]

def residenceReferenceRule (f : Residence) (r : ResidenceReference) : Branch String :=
  let source := residenceAnalogySource
  branch ("residence-reference-" ++ r.key) [source] f.right.position.id
    s!"§ {r.pinpoint} findet auf das konkret bezeichnete Wohnungsrecht entsprechende Anwendung."
    (f.foundationAt f.right.position.asOf source)

def unresolvedResidenceEffectRule (f : Residence) (r : ResidenceReference) : Branch String :=
  let source := residenceEffectsOpenSource
  branch ("specific-residence-effect-open-" ++ r.key) [source] f.right.position.id
    s!"Die Einzelwirkung aus § {r.pinpoint} ist für das konkret bezeichnete Wohnungsrecht gesondert zu prüfen."
    (.all [(residenceReferenceRule f r).guard,
      .fact "Übertragung der konkreten Tatbestandsmerkmale auf den bezeichneten Wohnbereich" .unknown [source]])

inductive NotificationTrigger where
  | destruction | damage | extraordinaryRepair | extraordinaryRenewal | unanticipatedDanger | assertedThirdRight
  deriving Repr

def NotificationTrigger.description : NotificationTrigger → String
  | .destruction => "Zerstörung"
  | .damage => "Beschädigung"
  | .extraordinaryRepair => "Erforderlichkeit einer außergewöhnlichen Ausbesserung"
  | .extraordinaryRenewal => "Erforderlichkeit einer außergewöhnlichen Erneuerung"
  | .unanticipatedDanger => "Erforderlichkeit einer Vorkehrung vor einer unvorhergesehenen Gefahr"
  | .assertedThirdRight => "Anmaßung eines Rechts durch einen Dritten"

inductive ResidentialCondition where
  | possession
  | preserveEconomicUse
  | substantialAlteration (withinProhibition : Evidence)
  | preserveCondition
  | ordinaryMaintenance (repairOrRenewal : Evidence) (ordinary : Evidence)
  | timelyNotice (trigger : NotificationTrigger) (qualifies : Evidence)
  | tolerateRepair (necessary : Evidence) (holderPerforms : Evidence)
  | usualWear (changedOrDeteriorated : Evidence) (lawfulUseCause : Evidence)
  deriving Repr

structure ResidentialAct where
  residence : Residence
  affectedPart : String
  reference : Occurrence
  condition : ResidentialCondition
  deriving Repr

def ResidentialAct.assessed (a : ResidentialAct) : String × String × Guard :=
  let source := residenceAnalogySource
  let fact (description : String) (status : Evidence) := Guard.fact description status [source]
  match a.condition with
  | .possession => ("possession-of-residential-area",
      "Die wohnungsberechtigte Person ist entsprechend § 1036 Abs. 1 zum Besitz des erfassten Wohnbereichs berechtigt.", .top)
  | .preserveEconomicUse => ("proper-residential-use",
      "Bei Ausübung des Wohnungsrechts sind entsprechend § 1036 Abs. 2 die bisherige wirtschaftliche Bestimmung des Bereichs und ordnungsmäßiges Wirtschaften zu wahren.", .top)
  | .substantialAlteration e => ("no-material-redesign",
      "Aus dem Wohnungsrecht folgt entsprechend § 1037 Abs. 1 keine Befugnis zur bezeichneten Umgestaltung oder wesentlichen Veränderung.",
      fact "Die konkrete Maßnahme ist eine Umgestaltung oder wesentliche Veränderung" e)
  | .preserveCondition => ("preserve-economic-condition",
      "Die wohnungsberechtigte Person hat entsprechend § 1041 für die Erhaltung des Wohnbereichs in seinem wirtschaftlichen Bestand zu sorgen.", .top)
  | .ordinaryMaintenance repair ordinary => ("ordinary-residence-maintenance",
      "Die konkret bezeichnete gewöhnliche Ausbesserung oder Erneuerung liegt entsprechend § 1041 der wohnungsberechtigten Person ob.",
      .all [fact "Die Maßnahme ist als Ausbesserung oder Erneuerung eingeordnet" repair,
        fact "Die Maßnahme gehört zur gewöhnlichen Unterhaltung des Wohnbereichs" ordinary])
  | .timelyNotice trigger qualifies => ("timely-owner-notice",
      "Die wohnungsberechtigte Person hat dem Eigentümer den konkreten Vorfall entsprechend § 1042 unverzüglich anzuzeigen.",
      fact (trigger.description ++ " im bezeichneten Wohnbereich ist festgestellt") qualifies)
  | .tolerateRepair necessary self => ("allow-owner-necessary-repair",
      "Führt die wohnungsberechtigte Person die erforderliche Maßnahme nicht selbst aus, muss sie deren Vornahme durch den Eigentümer entsprechend § 1044 gestatten.",
      .all [fact "Es handelt sich um eine erforderliche Ausbesserung oder Erneuerung" necessary,
        .deny (fact "Wohnungsberechtigte Person nimmt die Maßnahme selbst vor" self)])
  | .usualWear actual appropriate => ("no-responsibility-for-proper-use-wear",
      "Die konkret bezeichnete Veränderung oder Verschlechterung durch ordnungsmäßige Rechtsausübung hat die wohnungsberechtigte Person entsprechend § 1050 nicht zu vertreten.",
      .all [fact "Veränderung oder Verschlechterung ist eingetreten" actual,
        fact "Veränderung oder Verschlechterung wurde gerade durch ordnungsmäßige Rechtsausübung herbeigeführt" appropriate])

def residentialEffectRule (a : ResidentialAct) : Branch String :=
  let p := a.residence.right.position
  let source := residenceAnalogySource
  let (id, description, relevant) := a.assessed
  let title := match a.condition with
    | .timelyNotice _ _ => a.residence.beforeEvent a.reference source
    | _ => a.residence.atTime a.reference.atTime source
  branch id [source] p.id description
    (.all [title,
      observed a.reference p.asOf "Konkreter Prüfzeitpunkt und Vorgang im Wohnbereich" [source],
      .check "Geprüfter Vorgang betrifft den vom Wohnungsrecht betroffenen Bereich" (p.extent == a.affectedPart),
      relevant]) (some a.reference.atTime)

private def witnessed (name : String) (time : Tick) : Occurrence := ⟨name, time, .yes⟩
private def closed (item : α) : Record α := ⟨some item, .yes⟩
private def absent : Record α := { closed := .yes }
private def openResult (b : Branch String) : Bool := !b.supported && !(b.guard.established false)

private def plot : Possession.Thing := ⟨"Grundstück A", .land⟩
private def entry := witnessed "Eintragung persönliche Dienstbarkeit" 8
private def right : PersonalRight := ⟨⟨"Dienstbarkeit D", plot, "Alt-GmbH", "O", "Anlagenfläche F", entry, 40⟩,
  .specificUse "bestimmte Nutzungen auf F" .yes, .evaluated .yes, absent⟩
private def p := right.position
private def registryMatter : LandRegisterTransactions.Matter :=
  ⟨"Bestellung D", plot.id, p.counterparty, p.holder, "Amt A", .yes, p.asOf⟩
private def registerFacts : LandRegisterTransactions.AgreementFacts := {
  matter := registryMatter
  operation := .burdenLand p.id
  agreement := closed ⟨witnessed "Dingliche Einigung" 5, registryMatter.id, .burdenLand p.id,
    p.counterparty, p.holder, .yes, .yes⟩
  registration := closed ⟨entry, registryMatter.id, registryMatter.registry, .entry, .yes⟩
  statuteOtherwiseProvides := .no
  agreementContinuingAtCompletion := .yes
}
private def registered : PersonalRight := { right with foundation := .registry registerFacts .yes }
private def limitedActs : PersonalRight := { right with content := .other (.restrictActs "bestimmte Handlungen auf F" .yes) }
private def need : NeedBasedExtent := ⟨right, "konkret benötigter Teil von F", .yes, .yes⟩
private def delegation : ExerciseDelegation := ⟨right, p.holder, "Dritter T", "konkret abgegrenzte Nutzung",
  witnessed "Ausübungsüberlassung" 17, .yes, .yes⟩

private def facility (category : UseCategory) : ListedUse := ⟨"Anlage V", p.id, plot.id, category, .yes⟩
private def use := facility (.renewables .wind)
private def moved := witnessed "Dingliche Übertragung vollzogen" 25
private def tries := witnessed "Gewöhnlicher Übertragungsversuch" 20
private def listed : Transfer := ⟨.right right, .juridicalPerson, "Erwerber N", moved, .listed use, .wholeBundle, .yes⟩
private def ordinary : Transfer := { listed with route := .ordinary, occurred := tries }

private def joint := witnessed "Gesamtrechtsnachfolge" 24
private def corporate : Transfer := { listed with
  occurred := joint
  route := .corporate (.universal ⟨joint, p.holder, listed.acquirer, .yes, .yes, .no⟩) }
private def businessEvent := witnessed "Unternehmen und Recht vollzogen" 26
private def determination : UsufructTransferAndSpecialCases.AuthorityDetermination :=
  ⟨witnessed "Erklärung der zuständigen Landesbehörde" 22, "Land L", "Behörde L", businessEvent.name,
    "Betrieb B", p.id, p.holder, listed.acquirer, .byStateGovernment "Verordnung L" .yes, .yes, .yes⟩
private def business : UsufructTransferAndSpecialCases.BusinessSuccession :=
  ⟨"Betrieb B", businessEvent.name, .part, "Land L", .yes, .yes, closed determination, .yes⟩
private def corporateBusiness : Transfer := {
  corporate with occurred := businessEvent, route := .corporate (.business business) }

private def claim : GrantClaim := ⟨{ p with id := "Anspruch C", began := witnessed "Anspruch begründet" 4 }, .yes, right.content⟩
private def claimUse : ListedUse := { use with rightOrClaim := claim.position.id }
private def claimAssignment : Transfer := { listed with interest := .claim claim, route := .listed claimUse }
private def corporateClaim : Transfer := {
  corporate with interest := .claim claim, holderKind := .legallyCapablePartnership }

private def encumbrance : EncumbranceAttempt := ⟨.right right, .juridicalPerson, .pledge,
  witnessed "Verpfändung versucht" 18, .listed use, .yes⟩
private def duty : OwnerRelation :=
  ⟨⟨"Unterhaltungspflicht F", p.id, p.counterparty, p.holder, .yes, .yes⟩, plot.id, .yes⟩
private def agreement : OwnerAgreement := ⟨duty, witnessed "Vereinbarung O/Alt-GmbH" 19, .yes, .yes⟩
private def compensation : CompensationRequest := ⟨p.counterparty, plot.id, .yes, .yes⟩
private def lease : Letting := ⟨"Pachtvertrag P", plot.id, p.holder, "P", witnessed "Pacht wirksam vereinbart" 16,
  .lease, .yes, .yes⟩

private def overlapping : LandEasements.ConcurrentUse :=
  ⟨"Anderes Zugangsrecht E", "E", plot.id, .otherRightOfUse, .yes, .yes, .same, p.holder⟩
private def dissolution : HolderEnd := ⟨right, p.holder, .juridicalPerson, witnessed "Rechtsträger endet" 28, .yes, absent⟩
private def mortalRight : PersonalRight := { right with position := { p with holder := "A" } }
private def death : HolderEnd := ⟨mortalRight, "A", .naturalPerson, witnessed "Tod A" 30, .yes, absent⟩
private def entityThenContinues : HolderEnd := { dissolution with occurrence := joint, succession := closed corporate }
private def rightsEnded (f : PersonalRight) (event : Occurrence) : PersonalRight :=
  { f with ends := closed ⟨event, f.position.id, f.position.land.id, .yes⟩ }

private def homeTitle : PersonalRight := {
  mortalRight with
  position := { mortalRight.position with id := "Wohnungsrecht W", extent := "Wohnung im EG" }
  content := .specificUse "Wohnen im konkret abgegrenzten Erdgeschoss" .yes }
private def bundleExtent (r : PersonalRight) (area : BuildingPart) : ResidentialExtent :=
  ⟨r.position.id, r.position.land.id, r.position.extent, area, .yes⟩
private def home : Residence := ⟨homeTitle, .part "Haus H" "Erdgeschoss", .yes, .yes, .yes,
  some (bundleExtent homeTitle (.part "Haus H" "Erdgeschoss"))⟩
private def wholeHome : Residence :=
  let title := { homeTitle with
    position := { homeTitle.position with extent := "Ganzes Haus H" }
    content := .specificUse "Wohnnutzung des gesamten Hauses H" .yes }
  { home with right := title, area := .whole "Haus H", confirmedExtent := some (bundleExtent title (.whole "Haus H")) }
private def wrongHouse : Residence := { home with area := .part "Anderes Haus K" "Erdgeschoss" }
private def admission : Admission := ⟨home, "A", "B", "Wohnung im EG", witnessed "Aufnahme angefragt" 14, .family .yes⟩
private def facilityAccess : CommonFacility := ⟨home, "gemeinsamer Fahrradraum", "Haus H", "A", .yes⟩
private def residentialAct (condition : ResidentialCondition) : ResidentialAct :=
  ⟨home, "Wohnung im EG", witnessed "Vorgang im Wohnbereich" 19, condition⟩
private def destroyed := witnessed "Das zugeordnete Gebäude wird vollständig zerstört" 30
private def damageNotice : ResidentialAct := ⟨home, "Wohnung im EG", destroyed, .timelyNotice .destruction .yes⟩
private def noticeAfterEnd (endEvent : Occurrence) : ResidentialAct :=
  { damageNotice with residence := { home with right := rightsEnded home.right endEvent } }

theorem contentNeedAndDelegationCases :
    (contentRule registered false).eventAt = some 8 ∧
    (contentAllowedRule { registered with foundation := .unknown } false).supported = true ∧
    openResult (contentRule { registered with foundation := .unknown } false) = true ∧
    (contentRule { registered with position := { p with land := ⟨"Grundstück B", .land⟩ } } false).guard.established false = true ∧
    (contentRule limitedActs true).supported = true ∧
    (contentRule limitedActs false).guard.established false = true ∧
    (needBasedExtentRule need).supported = true ∧
    (needBasedExtentRule { need with doubtAfterConstruction := .no }).guard.established false = true ∧
    openResult (needBasedExtentRule { need with doubtAfterConstruction := .unknown }) = true ∧
    (exerciseDelegationRule delegation false).supported = true ∧
    (exerciseDelegationRule { delegation with legallyPermitted := .no } true).supported = true ∧
    openResult (exerciseDelegationRule { delegation with legallyPermitted := .unknown } false) = true := by decide

private def catalogue : List UseCategory := [.renewables .wind, .hydrogen .electrochemicalProduction,
  .transmission .water, .directlyServingFacility .districtHeating .yes, .telecommunications,
  .productTransport .yes, .rail .tram]

theorem ordinaryCorporateAndListedTransferCases :
    (noTransferRule ordinary).supported = true ∧
    (transferRule corporate true).eventAt = some 24 ∧
    (transferRule corporateClaim true).eventAt = some 24 ∧
    (noTransferRule corporate).guard.established false = true ∧
    (transferRule corporateBusiness true).eventAt = some 26 ∧
    (transferRule { corporateBusiness with route := .corporate (.business {
      business with order := closed { determination with interest := "anderes Recht" } }) } true).guard.established false = true ∧
    (catalogue.all fun use => (transferableForListedUse (.right right) .juridicalPerson (facility use)).supported) = true ∧
    (transferableForListedUse (.right right) .naturalPerson use).guard.established false = true ∧
    openResult (transferableForListedUse (.right right) .juridicalPerson (facility (.directlyServingFacility .water .unknown))) = true ∧
    (transferRule { listed with transferRequirementsMet := .no } false).guard.established false = true ∧
    (transferRule listed false).eventAt = some 25 ∧
    (noDivisionRule { listed with extent := .splitByPowers }).supported = true ∧
    (transferRule { listed with extent := .splitByPowers } false).guard.established false = true ∧
    (transferableForListedUse (.claim claim) .juridicalPerson claimUse).supported = true ∧
    (transferRule claimAssignment false).supported = true ∧
    openResult (transferRule { claimAssignment with extent := .splitByPowers } false) = true := by decide

theorem transferContinuationEffectsCases :
    (noEncumbranceUnderTransferRule encumbrance).supported = true ∧
    (noEncumbranceUnderTransferRule { encumbrance with basis := .corporate, sought := .attachment }).supported = true ∧
    (noEncumbranceUnderTransferRule { encumbrance with basis := .other }).guard.established false = true ∧
    (ownerRelationTransitionRule listed duty).eventAt = some 25 ∧
    (ownerRelationTransitionRule listed { duty with parcel := "Grundstück B" }).guard.established false = true ∧
    (agreementFollowsRule listed agreement).supported = true ∧
    (agreementFollowsRule listed { agreement with made := witnessed "Spätere Vereinbarung" 27 }).guard.established false = true ∧
    (noTransferCompensationRule listed compensation).supported = true ∧
    (noTransferCompensationRule listed { compensation with fromTransferItself := .no }).guard.established false = true ∧
    (lettingReferenceRule listed lease false).eventAt = some 25 ∧
    openResult (lettingReferenceRule listed lease true) = true ∧
    (lettingReferenceRule listed { lease with parcel := "Grundstück B" } false).guard.established false = true := by decide

theorem easementAnalogyAndEndCases :
    (easementReferences.map (·.paragraph)) = ["1020", "1021", "1022", "1023", "1024", "1026", "1027", "1028", "1029", "1061"] ∧
    (equitableUseRule right overlapping).supported = true ∧
    (equitableUseRule right { overlapping with ranking := .different }).guard.established false = true ∧
    openResult (equitableUseRule right { overlapping with ranking := .unknown }) = true ∧
    (holderEndRule death false).eventAt = some 30 ∧
    (holderEndRule dissolution true).eventAt = some 28 ∧
    (holderEndRule entityThenContinues true).guard.established false = true ∧
    openResult (holderEndRule { entityThenContinues with occurrence := witnessed "Anderes gleichzeitiges Ende" 24 } true) = true ∧
    (transferRule { listed with interest := .right (rightsEnded right moved) } false).supported = true ∧
    openResult (transferRule { listed with interest := .right (rightsEnded right (witnessed "Anderes gleichzeitiges Ende" 25)) } false) = true ∧
    (transferRule { listed with interest := .right (rightsEnded right (witnessed "Recht vorher beendet" 24)) } false).guard.established false = true := by decide

theorem exclusiveResidenceAndCorrespondingRulesCases :
    (residentialRightRule home).supported = true ∧
    (residenceAllowedRule { home with right := { home.right with foundation := .unknown } }).supported = true ∧
    openResult (residentialRightRule { home with right := { home.right with foundation := .unknown } }) = true ∧
    (residentialRightRule { home with ownerExcludedFromArea := .no }).guard.established false = true ∧
    openResult (residentialRightRule { home with apartmentUse := .unknown }) = true ∧
    (admissionRule admission false).supported = true ∧
    (admissionRule { admission with role := .customaryService .yes } true).supported = true ∧
    (admissionRule { admission with role := .care .yes } true).supported = true ∧
    openResult (admissionRule { admission with role := .care .unknown } true) = true ∧
    (commonFacilityRule facilityAccess).supported = true ∧
    (residentialRightRule wholeHome).supported = true ∧
    (commonFacilityRule { facilityAccess with residence := wholeHome }).guard.established false = true ∧
    (residentialRightRule wrongHouse).guard.established false = true ∧
    openResult (residentialRightRule { home with confirmedExtent := none }) = true ∧
    (commonFacilityRule { facilityAccess with residence := wrongHouse, building := "Anderes Haus K" }).guard.established false = true ∧
    (residenceReferences.map (·.pinpoint)) = ["1031", "1034", "1036", "1037 Abs. 1", "1041", "1042", "1044", "1049", "1050", "1057", "1062"] ∧
    (residentialEffectRule (residentialAct .possession)).supported = true ∧
    (residentialEffectRule (residentialAct (.timelyNotice .assertedThirdRight .yes))).supported = true ∧
    (residentialEffectRule (noticeAfterEnd destroyed)).eventAt = some 30 ∧
    (residentialEffectRule (noticeAfterEnd (witnessed "Anderes früheres Ende" 29))).guard.established false = true ∧
    openResult (residentialEffectRule (noticeAfterEnd (witnessed "Anderes gleichzeitig datiertes Ende" 30))) = true ∧
    (residentialEffectRule (residentialAct (.ordinaryMaintenance .yes .no))).guard.established false = true ∧
    openResult (residentialEffectRule (residentialAct (.usualWear .yes .unknown))) = true ∧
    openResult (unresolvedResidenceEffectRule home .limitation1057) = true := by decide

private def demo (id description : String) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  ⟨"PD-" ++ id, description, findings, some 40, [], issues⟩

private def contentCases : List PackageCase := [
  demo "BESTELLUNG-EINZELNUTZUNG" "D ist für konkret begrenzte Nutzungen bestimmter Grundstücksteile bestellt. Die dingliche Einigung t5 und die einschlägige Eintragung t8 sind belegt."
    [contentRule registered false],
  demo "BESTELLUNG-VOLLZUG-OFFEN" "Die abgegrenzte Nutzung kann Inhalt einer persönlichen Dienstbarkeit sein. Der konkrete Vollzug der Bestellung ist noch ungeklärt."
    [contentAllowedRule { registered with foundation := .unknown } false, contentRule { registered with foundation := .unknown } false],
  demo "BESTELLUNG-ANDERES-GRUNDSTUECK" "Die Eintragung betrifft Grundstück A; geprüft wird eine behauptete Bestellung für Grundstück B."
    [contentRule { registered with position := { p with land := ⟨"Grundstück B", .land⟩ } } false],
  demo "BESTELLUNG-SONSTIGE-BEFUGNIS" "D sieht ein zulässiges Verbot konkret bezeichneter Handlungen auf F vor."
    [contentRule limitedActs true, contentRule limitedActs false],
  demo "ENTSPRECHENDE-EINZELNORMEN" "Die Bestellung von D ist wirksam. Die genaue Zuordnung der referenzierten Grundstücksvorschriften ist Teil der Prüfung."
    (easementReferences.map (easementReferenceRule right)),
  demo "ENTSPRECHENDE-EINZELFOLGEN-OFFEN" "Die Parteien benötigen konkrete Folgeregeln, insbesondere zu Besitzschutz und Anspruchsverjährung."
    ([.considerateExercise1020, .maintenance1021, .structures1022, .relocation1023, .servientDivision1026,
      .protection1027, .limitation1028, .possessoryProtection1029].map (unresolvedEasementEffectRule right)),
  demo "GLEICHRANG-KOLLISION" "D und ein anderes Nutzungsrecht sind gleichrangig, betreffen dasselbe Grundstück und sind teilweise unvereinbar."
    [equitableUseRule right overlapping],
  demo "VERSCHIEDENER-RANG" "Dasselbe Grundstück und teilweise unvereinbare Rechte sind belegt; die Rechte sind verschiedenrangig."
    [equitableUseRule right { overlapping with ranking := .different }],
  demo "TOD-BERECHTIGTE-PERSON" "A ist als natürliche Person Berechtigte. Ihr Tod tritt t30 ein; kein früheres Ende des Rechts ist in der vollständigen Akte belegt."
    [holderEndRule death false],
  demo "ENDE-RECHTSTRAEGER" "Die Alt-GmbH endet rechtlich t28. Eine Nachfolge ist ausdrücklich ausgeschlossen."
    [holderEndRule dissolution true],
  demo "ENDE-MIT-NACHFOLGE" "Das Ende und die belegte Gesamtrechtsnachfolge derselben Dienstbarkeit betreffen denselben rechtlichen Vorgang t24."
    [holderEndRule entityThenContinues true, transferRule corporate true],
  demo "UMFANG-PERSOENLICHES-BEDUERFNIS" "Nach Auslegung bleibt eine Abgrenzungsfrage; der geprüfte Teil entspricht dem belegten persönlichen Bedürfnis."
    [needBasedExtentRule need],
  demo "UMFANG-KEIN-ZWEIFEL" "Eine rechtliche Auslegung hat die Frage zum Umfang eindeutig beantwortet; ein Restzweifel ist ausdrücklich ausgeschlossen."
    [needBasedExtentRule { need with doubtAfterConstruction := .no }],
  demo "UMFANG-AUSLEGUNG-OFFEN" "Ob nach Auslegung überhaupt ein Rechtszweifel verbleibt, ist noch ungeklärt."
    [needBasedExtentRule { need with doubtAfterConstruction := .unknown }]]

private def disposalCases : List PackageCase := [
  demo "ORDENTLICHE-UEBERTRAGUNG-GESPERRT" "Konkret geprüft wird ein gewöhnlicher Übertragungsversuch ohne geltend gemachten Sonderweg."
    [noTransferRule ordinary],
  demo "UEBERLASSUNG-GESTATTET" "D bleibt bei der Alt-GmbH. Dem Dritten T wird nur die ausdrücklich gestattete Ausübung überlassen."
    [exerciseDelegationRule delegation false],
  demo "UEBERLASSUNG-NICHT-GESTATTET" "Der konkret geprüfte Ausübungsweg ist rechtlich ausdrücklich nicht gestattet."
    [exerciseDelegationRule { delegation with legallyPermitted := .no } false,
      exerciseDelegationRule { delegation with legallyPermitted := .no } true],
  demo "UEBERLASSUNG-OFFEN" "Der Umfang der Gestattung bleibt ungeklärt."
    [exerciseDelegationRule { delegation with legallyPermitted := .unknown } false],
  demo "GESAMTRECHTSNACHFOLGE" "Die juristische Person und der Übergang genau der Dienstbarkeit in der Gesamtrechtsnachfolge auf N sind belegt."
    [transferRule corporate true, noTransferRule corporate],
  demo "ANSPRUCH-GESAMTRECHTSNACHFOLGE" "Eine rechtsfähige Personengesellschaft ist Inhaberin des Einräumungsanspruchs C. Bei Gesamtrechtsnachfolge t24 ist der Übergang von C auf N belegt."
    [transferRule corporateClaim true],
  demo "UNTERNEHMENSTEIL" "Mit dem konkret übertragenen Betriebsteil wird D t26 übertragen. Die zuständige Landesbehörde hat die Voraussetzungen für D t22 bestätigt."
    [transferRule corporateBusiness true],
  demo "UNTERNEHMENSTEIL-FALSCHE-BEHOERDENZUORDNUNG" "Die Erklärung der Landesbehörde bezieht sich bei sonst passenden Angaben auf ein anderes Recht."
    [transferRule { corporateBusiness with route := .corporate (.business {
      business with order := closed { determination with interest := "anderes Recht" } }) } true],
  demo "KATALOG" "Für getrennt geprüfte, jeweils gleiche Rechtspositionen ist der bezeichnete Anlagentyp im gesetzlichen Katalog und im Umfang der Dienstbarkeit festgestellt."
    (catalogue.map (fun kind => transferableForListedUse (.right right) .juridicalPerson (facility kind))),
  demo "PERSOENLICHER-INHABER" "Dieselbe Windenergienutzung ist erfasst, bisheriger Berechtigter ist aber eine natürliche Person."
    [transferableForListedUse (.right mortalRight) .naturalPerson use],
  demo "ANLAGE-MITTELBAR" "Die Anlage dient der Fortleitung nur mittelbar."
    [transferableForListedUse (.right right) .juridicalPerson (facility (.directlyServingFacility .water .no))],
  demo "ANLAGE-DIREKTHEIT-OFFEN" "Ob die zugehörige Anlage der konkret bezeichneten Fortleitung unmittelbar dient, ist offen."
    [transferableForListedUse (.right right) .juridicalPerson (facility (.directlyServingFacility .water .unknown))],
  demo "UEBERTRAGBAR-VOLLZUG-FEHLT" "Windenergienutzung und juristische Person sind belegt. Ein für den tatsächlichen Übergang erforderlicher Vollzugsakt fehlt."
    [transferableForListedUse (.right right) .juridicalPerson use, transferRule { listed with transferRequirementsMet := .no } false],
  demo "UEBERTRAGUNG-VOLLZUG" "Die volle, übertragbare Dienstbarkeit geht mit dem wirksam vollzogenen Rechtsakt t25 auf N über."
    [transferRule listed false],
  demo "SPALTUNG-NACH-BEFUGNISSEN" "Der Rechtsakt soll ausschließlich einzelne Befugnisse aus D abspalten."
    [transferRule { listed with extent := .splitByPowers } false, noDivisionRule { listed with extent := .splitByPowers }],
  demo "ERWERBSANSPRUCH-ABGETRETEN" "Die Alt-GmbH verfügt über einen durchsetzbaren Anspruch auf Einräumung der Dienstbarkeit zur Windenergienutzung. Die Abtretung des ganzen Anspruchs ist wirksam vollzogen."
    [transferableForListedUse (.claim claim) .juridicalPerson claimUse, transferRule claimAssignment false],
  demo "ERWERBSANSPRUCH-TEIL-OFFEN" "Gegenstand ist ein Anspruch auf Einräumung; die rechtliche Teilbarkeit des Anspruchs ist für den Versuch nicht geklärt."
    [transferRule { claimAssignment with extent := .splitByPowers } false]
    ["Die Reichweite einer Teilabtretung des Anspruchs wird gesondert beurteilt."],
  demo "UEBERTRAGUNG-GLEICHES-EREIGNIS" "Das Ende beim bisherigen Inhaber ist genau dem wirksamen Übertragungsvorgang t25 zugeordnet."
    [transferRule { listed with interest := .right (rightsEnded right moved) } false],
  demo "UEBERTRAGUNG-GLEICHE-ZEITMARKE-OFFEN" "Auf t25 ist eine eigenständige Beendigungsakte vermerkt; ihre rechtliche Reihenfolge gegenüber dem versuchten Übergang ist unbekannt."
    [transferRule { listed with interest := .right (rightsEnded right (witnessed "Anderes gleichzeitiges Ende" 25)) } false]]

private def effectsCases : List PackageCase := [
  demo "BESONDERE-PFAENDUNG" "Pfändung wird im konkreten Fall allein auf die entsprechende Regel zum Übergang bei juristischen Personen gestützt."
    [noEncumbranceUnderTransferRule { encumbrance with basis := .corporate, sought := .attachment }],
  demo "BESONDERE-VERPFAENDUNG" "Ein Gläubiger beruft sich für eine Verpfändung allein auf die Übertragbarkeit der gelisteten Windenergiedienstbarkeit."
    [noEncumbranceUnderTransferRule encumbrance],
  demo "BESONDERER-UNTERNIESSBRAUCH" "Ein Nießbrauch an der Dienstbarkeit soll allein aus der gesetzlichen Übertragbarkeit hergeleitet werden."
    [noEncumbranceUnderTransferRule { encumbrance with sought := .additionalUsufruct }],
  demo "BESTEHENDES-INNENVERHAELTNIS" "Die konkret belegte Grundstückspflicht und eine zugeordnete Vereinbarung betreffen das unveränderte Eigentümerverhältnis beim wirksamen Übergang."
    [ownerRelationTransitionRule listed duty, agreementFollowsRule listed agreement, noTransferCompensationRule listed compensation],
  demo "INNENVERHAELTNIS-ANDERER-GEGENSTAND" "Die behauptete Pflicht betrifft Grundstück B statt des konkret belasteten Grundstücks A."
    [ownerRelationTransitionRule listed { duty with parcel := "Grundstück B" }],
  demo "MIETE-UND-PACHT" "Die wirksame Pacht der Alt-GmbH über dasselbe Grundstück überdauert das konkrete Recht. Der separate Übergang ist auf t25 datiert."
    [lettingReferenceRule listed lease false, lettingReferenceRule listed lease true]]

private def residenceCases : List PackageCase := [
  demo "WOHNUNGSRECHT-EG" "A ist das Wohnungsrecht am Erdgeschoss von Haus H unter Ausschluss des Eigentümers im selben Bereich wirksam bestellt."
    [residentialRightRule home],
  demo "WOHNUNGSRECHT-VOLLZUG-OFFEN" "Das Erdgeschoss und die ausschließliche Wohnnutzung sind im Entwurf konkret bezeichnet; die tatsächliche Bestellung ist offen."
    [residenceAllowedRule { home with right := { home.right with foundation := .unknown } },
      residentialRightRule { home with right := { home.right with foundation := .unknown } }],
  demo "WOHNUNGSRECHT-EIGENTUEMER-NUTZT-MIT" "Im bezeichneten Wohnbereich bleibt die Wohnnutzung durch den Eigentümer nach der rechtlichen Einordnung ausdrücklich zugelassen."
    [residentialRightRule { home with ownerExcludedFromArea := .no }],
  demo "WOHNUNGSNUTZUNG-OFFEN" "Die konkrete rechtliche Bestimmung des Bereichs als Wohnung ist unklar."
    [residentialRightRule { home with apartmentUse := .unknown }],
  demo "WOHNUNGSRECHT-ANDERES-HAUS" "Die rechtlich wirksame Bestellung betrifft Haus H. Die beantragte Wohn- und Mitbenutzung betrifft Haus K auf derselben Parzelle."
    [residentialRightRule wrongHouse,
      commonFacilityRule { facilityAccess with residence := wrongHouse, building := "Anderes Haus K" }],
  demo "WOHNUNGSBEREICH-ZUORDNUNG-OFFEN" "Zwei Wohnbereiche sind auf dem Grundstück bezeichnet. Welchen dieser Bereiche die Bestellung einschließt, bleibt ungeklärt."
    [residentialRightRule { home with confirmedExtent := none }],
  demo "AUFNAHME-FAMILIE" "A will die feststehend zur Familie gehörende Person B in den bezeichneten Wohnbereich aufnehmen."
    [admissionRule admission false],
  demo "AUFNAHME-HAUSHALTSPERSON" "B ist ausdrücklich zur standesmäßigen Bedienung in der Wohnung erforderlich."
    [admissionRule { admission with role := .customaryService .yes } true],
  demo "AUFNAHME-PFLEGE" "B ist ausdrücklich zur Pflege in der Wohnung erforderlich."
    [admissionRule { admission with role := .care .yes } true],
  demo "AUFNAHME-PFLEGEBEDARF-OFFEN" "Die Erforderlichkeit der Pflege durch B ist noch ungeklärt."
    [admissionRule { admission with role := .care .unknown } true],
  demo "GEMEINSCHAFTLICHER-FAHRRADRAUM" "Das Wohnungsrecht betrifft das Erdgeschoss. Der Fahrradraum des Gebäudes ist zum gemeinschaftlichen Gebrauch der Bewohner bestimmt."
    [commonFacilityRule facilityAccess],
  demo "GANZES-GEBAEUDE" "Die geprüfte Bestellung erfasst das ganze Gebäude. Ein Mitbenutzungsrecht wird ausschließlich aus § 1093 Abs. 3 geprüft."
    [commonFacilityRule { facilityAccess with residence := wholeHome }],
  demo "WOHNUNGSRECHT-VERWEISUNGEN" "Für das wirksam bestellte Wohnungsrecht werden die in § 1093 Abs. 1 Satz 2 erfassten Anschlussnormen ausgegeben."
    (residenceReferences.map (residenceReferenceRule home)),
  demo "WOHNUNGSRECHT-EINZELFOLGEN-OFFEN" "Bei einem bestimmten Wohnungsrecht bleiben einzelne Wirkungen für Zubehör, Bestandsaufnahme, Verwendungsersatz, Sonderverjährung und Freigabe offen."
    ([.accessory1031, .inventory1034, .expenses1049, .limitation1057, .releaseAccessory1062].map (unresolvedResidenceEffectRule home)),
  demo "WOHNUNGSRECHT-BESITZ-ERHALTUNG" "A beansprucht den Besitz und die Erhaltung des erfassten Wohnbereichs. Die konkret geprüfte Ausbesserung ist gewöhnliche Unterhaltung."
    ([.possession, .preserveEconomicUse, .preserveCondition, .ordinaryMaintenance .yes .yes].map
      (fun c => residentialEffectRule (residentialAct c))),
  demo "WOHNUNGSRECHT-UMGESTALTUNG" "Im geprüften Bereich sieht der konkrete Vorgang eine wesentliche bauliche Veränderung vor."
    [residentialEffectRule (residentialAct (.substantialAlteration .yes))],
  demo "WOHNUNGSRECHT-ANZEIGE-UND-REPARATUR" "Ein Drittrecht wird im bezeichneten Wohnbereich angemaßt. A nimmt die konkret erforderliche Ausbesserung ausdrücklich nicht selbst vor."
    [residentialEffectRule (residentialAct (.timelyNotice .assertedThirdRight .yes)),
      residentialEffectRule (residentialAct (.tolerateRepair .yes .no))],
  demo "WOHNUNGSRECHT-ANZEIGE-BEI-ZERSTOERUNG" "Die Zerstörung des zugeordneten Gebäudes t30 ist zugleich der festgestellte Grund für das Ende des Wohnungsrechts."
    [residentialEffectRule (noticeAfterEnd destroyed)],
  demo "WOHNUNGSRECHT-ANZEIGE-BEI-SPAETERER-ZERSTOERUNG" "Das Recht ist durch einen anderen Vorgang t29 beendet. Das Gebäude wird erst t30 zerstört."
    [residentialEffectRule (noticeAfterEnd (witnessed "Anderes früheres Ende" 29))],
  demo "WOHNUNGSRECHT-ANZEIGE-REIHENFOLGE-OFFEN" "Eigenständiges Ende und Zerstörung des Gebäudes sind beide auf t30 datiert. Ihre rechtliche Reihenfolge ist offen."
    [residentialEffectRule (noticeAfterEnd (witnessed "Anderes gleichzeitig datiertes Ende" 30))],
  demo "WOHNUNGSRECHT-ABNUTZUNG" "Die konkret bezeichnete Verschlechterung wurde gerade durch ordnungsmäßige Ausübung des Wohnungsrechts verursacht."
    [residentialEffectRule (residentialAct (.usualWear .yes .yes))]]

def package : Package := {
  id := "personal-servitude-and-residence"
  title := "Beschränkte persönliche Dienstbarkeit und Wohnungsrecht (§§ 1090–1093 BGB)"
  cases := contentCases ++ disposalCases ++ effectsCases ++ residenceCases
}

end GermanLegalLean.BGB.PersonalServitudeAndResidence
