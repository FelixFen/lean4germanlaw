import GermanLegalLean.Statutes.BGB.LandPachtUseChanges

namespace GermanLegalLean.BGB.LandPachtLien

open AvoidanceGrounds (Moment Observation)
open PachtContracts (fact gap relate branch)
open LandPachtUseChanges (MatterRef LandMatter RelatedAct before)

abbrev lienSource := "bgb.592.1.1.pacht-lien-on-tenant-items-and-fruits"
abbrev futureSource := "bgb.592.1.2.no-enforcement-for-future-compensation-claims"
abbrev attachableSource := "bgb.592.1.3.attachable-things-and-farm-specific-exceptions"
abbrev correspondingSource := "bgb.592.1.4.apply-lease-lien-removal-and-security-rules"

inductive SecuredClaimKind where
  | existingFromPacht (legallyClassified : Evidence)
  | futureCompensationFromPacht (legallyClassified : Evidence)
  | other (legallyOutside : Evidence)
  | unknown | disputed
  deriving Repr

structure SecuredClaim where
  key : MatterRef
  holder : String
  debtor : String
  kind : SecuredClaimKind
  deriving Repr

def SecuredClaim.qualifies (c : SecuredClaim) (f : LandMatter) : Guard :=
  if c.key.pacht != f.lease.ref || c.key.subject.isEmpty then gap lienSource "Konkrete gesicherte Forderung aus demselben Landpachtverhältnis"
  else .all [.check "Der Verpächter ist Gläubiger und der Pächter Schuldner der Forderung"
      (c.holder == f.lease.ref.landlord && c.debtor == f.lease.ref.tenant),
    match c.kind with
    | .existingFromPacht e | .futureCompensationFromPacht e => fact lienSource "Die Forderung hat ihren konkret belegten Grund in der Pacht" e
    | .other .yes => .bottom
    | .disputed | .other .disputed => fact lienSource "Rechtlich erheblicher Grund der Forderung ist streitig" .disputed
    | _ => gap lienSource "Die Forderung stammt rechtlich aus diesem Pachtverhältnis"]

def SecuredClaim.futureCompensation (c : SecuredClaim) : Guard :=
  match c.kind with
  | .futureCompensationFromPacht e => fact futureSource "Die geprüfte Forderung ist eine künftige Entschädigungsforderung" e
  | .existingFromPacht .yes | .other .yes => .bottom
  | .disputed => fact futureSource "Rechtliche Einordnung als künftige Entschädigung ist streitig" .disputed
  | _ => gap futureSource "Rechtliche Einordnung als künftige Entschädigungsforderung"

inductive ObjectOrigin where
  | tenantItem (introduced : Observation) (ownedByTenant : Evidence) (introducedToThisPlot : Evidence)
  | pachtFruit (producedOrSeparated : Observation) (legallyFruitOfThisPlot : Evidence)
  | other (legallyExcluded : Evidence)
  | unknown | disputed
  deriving Repr

def ObjectOrigin.attachmentEvent : ObjectOrigin → Observation
  | .tenantItem introduced _ _ => introduced
  | .pachtFruit produced _ => produced
  | .other .yes => .absent
  | .disputed | .other .disputed => .disputed
  | _ => .unknown

def ObjectOrigin.qualifies (o : ObjectOrigin) (f : LandMatter) : Guard :=
  match o with
  | .tenantItem atTime owner site => .all [
    atTime.seen f.lease.asOf "Einbringung der konkret bezeichneten Sache" [lienSource],
    fact lienSource "Die eingebrachte Sache gehört dem Pächter" owner,
    fact lienSource "Diese Sache wurde auf gerade die Pachtsache eingebracht" site]
  | .pachtFruit atTime fruit => .all [
    atTime.seen f.lease.asOf "Tatsächliche Entstehung der erfassten Früchte" [lienSource],
    fact lienSource "Die konkrete Sache ist rechtlich Frucht dieser Pachtsache" fruit]
  | .other .yes => .bottom
  | .disputed | .other .disputed => fact lienSource "Zuordnung zu eingebrachten Sachen oder Früchten ist streitig" .disputed
  | _ => gap lienSource "Einbringung und Eigentum des Pächters oder Eigenschaft als Frucht für dieses Pfandobjekt"

inductive EnforcementException where
  | professionalEquipment (zpo811OneOneB : Evidence)
  | professionalAnimal (zpo811OneEightB : Evidence)
  | other (bothProvisionsReviewedAndExcluded : Evidence)
  | unknown | disputed
  deriving Repr

def EnforcementException.applies (e : EnforcementException) : Guard :=
  match e with
  | .professionalEquipment e => fact attachableSource "Diese Sache erfüllt § 811 Absatz 1 Nummer 1 Buchstabe b ZPO" e
  | .professionalAnimal e => fact attachableSource "Dieses Tier erfüllt § 811 Absatz 1 Nummer 8 Buchstabe b ZPO" e
  | .other .yes => .bottom
  | .other .disputed | .disputed => fact attachableSource "Einordnung in die genau verwiesenen ZPO-Fallgruppen ist streitig" .disputed
  | _ => gap attachableSource "Zugehörigkeit zu einer der beiden in § 592 Satz 3 verwiesenen ZPO-Fallgruppen"

structure Lien where
  object : LandMatter
  claim : SecuredClaim
  origin : ObjectOrigin
  normallyAttachable : Evidence := .unknown
  agricultureActuallyOperatedByTenant : Evidence := .unknown
  agriculturalException : EnforcementException := .unknown
  deriving Repr

def Lien.attachable (p : Lien) : Guard := .any [
  fact attachableSource "Die konkret bezeichnete Sache unterliegt der Pfändung" p.normallyAttachable,
  .all [fact attachableSource "Der Pächter betreibt tatsächlich Landwirtschaft" p.agricultureActuallyOperatedByTenant,
    p.agriculturalException.applies]]

def Lien.arises (p : Lien) : Guard := .all [p.object.scope lienSource,
  p.claim.qualifies p.object,p.origin.qualifies p.object,p.attachable]

def Lien.enforceableBeforeAdditionalLimits (p : Lien) : Guard := .all [p.arises,.deny p.claim.futureCompensation]

structure Removal where
  key : MatterRef
  fromThisPlot : Evidence := .unknown
  removed : Observation := .unknown
  landlordKnewOfRemoval : Evidence := .unknown
  landlordObjectedAtRemoval : Evidence := .unknown
  ordinaryLivingCircumstances : Evidence := .unknown
  retainedItemsPlainlySufficient : Evidence := .unknown
  movedOut : Observation := .unknown
  deriving Repr

def Removal.connected (m : Removal) (p : Lien) : Guard :=
  if m.key != p.object.matter then gap correspondingSource "Entfernung betrifft genau diese Pfandsache und Pachtsache"
  else .all [p.arises,fact correspondingSource "Entfernung des Pfandobjekts vom konkret verpachteten Grundstück" m.fromThisPlot]

def Removal.completed (m : Removal) (p : Lien) : Guard := .all [
  m.connected p,
  m.removed.seen p.object.lease.asOf "Die konkret bezeichnete Sache wurde vom Grundstück entfernt" [correspondingSource],
  before p.origin.attachmentEvent m.removed correspondingSource "Die Entfernung geschah nach Einbringung der Sache oder Entstehung der Frucht"]

def Removal.mayObject (m : Removal) (p : Lien) : Guard := .all [m.connected p,
  .deny (.any [fact correspondingSource "Entfernung entspricht den gewöhnlichen Lebensverhältnissen" m.ordinaryLivingCircumstances,
    fact correspondingSource "Die zurückbleibenden Sachen reichen offenbar zur Sicherung aus" m.retainedItemsPlainlySufficient])]

def Removal.exceptionToLoss (m : Removal) (p : Lien) : Guard := .any [
  .deny (fact correspondingSource "Der Verpächter wusste im maßgeblichen Zeitpunkt von der Entfernung" m.landlordKnewOfRemoval),
  .all [m.mayObject p,fact correspondingSource "Der Verpächter hat der Entfernung rechtlich erheblich widersprochen" m.landlordObjectedAtRemoval]]

def Removal.lostOnRemoval (m : Removal) (p : Lien) : Guard := .all [m.completed p,.deny (m.exceptionToLoss p)]

def Removal.mayPreventWithoutCourt (m : Removal) (p : Lien) : Guard := .all [
  p.enforceableBeforeAdditionalLimits,m.mayObject p,
  .deny (m.removed.seen p.object.lease.asOf "Die konkret geplante Entfernung ist bereits durchgeführt" [correspondingSource])]

def Removal.mayTakePossessionDuringExit (m : Removal) (p : Lien) : Guard := .all [
  p.enforceableBeforeAdditionalLimits,m.connected p,
  .deny (m.removed.seen p.object.lease.asOf "Die konkret betroffene Sache wurde bereits entfernt" [correspondingSource]),
  m.movedOut.seen p.object.lease.asOf "Konkreter Auszug des Pächters ist belegt" [correspondingSource]]

structure RecoveryWindow where
  item : MatterRef
  knowledge : Observation
  assessmentTime : Moment
  firstTimeAfterOneMonth : Option Moment := none
  legallyDeterminedForThisKnowledge : Evidence := .unknown
  judicialAssertion : Observation := .unknown
  judicialAssertionForThisRecoveryClaim : Evidence := .unknown
  deriving Repr

def RecoveryWindow.missed (w : RecoveryWindow) (m : Removal) (p : Lien) : Guard :=
  let f := p.object
  if w.item != f.matter then gap correspondingSource "Monatsfrist betrifft dieselbe Entfernung und Rückforderung"
  else .all [m.completed p,
    w.knowledge.seen f.lease.asOf "Kenntnis des Verpächters von der konkreten Entfernung" [correspondingSource],
    relate m.removed w.knowledge Moment.noLaterThan correspondingSource "Kenntnis bezieht sich auf die bereits erfolgte Entfernung",
    if !(PachtContracts.sameMoment w.assessmentTime f.lease.asOf) then gap correspondingSource "Fristbefund muss den zugrunde gelegten Zeitpunkt abdecken"
    else .top,
    fact correspondingSource "Rechtlich maßgeblicher Monatsablauf seit dieser Kenntnis ist bestimmt" w.legallyDeterminedForThisKnowledge,
    match w.firstTimeAfterOneMonth with
    | none => gap correspondingSource "Zeitgrenze nach Ablauf des Monats"
    | some cutoff => .all [
      .check s!"Monatsgrenze {cutoff.display} ist erreicht" (cutoff.noLaterThan f.lease.asOf),
      before w.knowledge (.occurred cutoff) correspondingSource "Ende der Monatsfrist liegt nach der Kenntnisnahme",
      .deny (.all [w.judicialAssertion.seen f.lease.asOf "Herausgabeanspruch ist rechtzeitig gerichtlich geltend gemacht" [correspondingSource],
        fact correspondingSource "Gerichtliche Geltendmachung betrifft genau den bezeichneten Rückforderungsanspruch"
          w.judicialAssertionForThisRecoveryClaim,
        relate m.removed w.judicialAssertion Moment.noLaterThan correspondingSource "Gerichtliche Rückforderung liegt seit der Entfernung vor",
        relate w.judicialAssertion (.occurred cutoff) (fun made boundary => !boundary.noLaterThan made)
          correspondingSource "Gerichtliche Geltendmachung liegt vor der ersten Zeitmarke nach Fristablauf"])]]

def Removal.mayReclaim (m : Removal) (p : Lien) (w : RecoveryWindow) : Guard := .all [
  p.enforceableBeforeAdditionalLimits,m.completed p,m.exceptionToLoss p,.deny (w.missed m p)]

def Removal.mayDemandPossessionAfterExit (m : Removal) (p : Lien) (w : RecoveryWindow) : Guard := .all [
  m.mayReclaim p w,m.movedOut.seen p.object.lease.asOf "Der Pächter ist ausgezogen" [correspondingSource]]

inductive SecurityScope where
  | wholeEnforcement (adequatelySecuresExactClaim : Evidence)
  | individualItem (postedValueCents itemValueCents : Nat) (bothValuesEstablished : Evidence)
  | unknown | disputed
  deriving Repr

structure AlternativeSecurity where
  object : MatterRef
  claim : MatterRef
  furnished : RelatedAct
  scope : SecurityScope
  deriving Repr

def AlternativeSecurity.given (s : AlternativeSecurity) (p : Lien) : Guard :=
  let f := p.object
  if s.object != f.matter || s.claim != p.claim.key then gap correspondingSource "Sicherheit betrifft dieselbe Forderung und denselben Pfandgegenstand"
  else .all [p.arises,s.furnished.applies f f.lease.ref.tenant f.lease.ref.landlord correspondingSource "Sicherheitsleistung des Pächters ist erfolgt"]

def AlternativeSecurity.avertsEnforcement (s : AlternativeSecurity) (p : Lien) : Guard := .all [s.given p,
  match s.scope with
  | .wholeEnforcement e => fact correspondingSource "Sicherheit deckt die Geltendmachung des konkret betroffenen Pfandrechts rechtlich ab" e
  | .individualItem .. => .bottom
  | .disputed => fact correspondingSource "Umfang der Sicherheitsleistung ist streitig" .disputed
  | .unknown => gap correspondingSource "Ist die Sicherheit für die Geltendmachung wegen derselben Forderung ausreichend?"]

def AlternativeSecurity.releasesIndividualItem (s : AlternativeSecurity) (p : Lien) : Guard := .all [s.given p,
  match s.scope with
  | .individualItem posted worth evaluated => .all [
    fact correspondingSource "Wert der einzelnen Sache und Höhe der tatsächlich geleisteten Sicherheit sind rechtlich bestimmt" evaluated,
    .check "Sicherheit erreicht den Wert des einzelnen Pfandgegenstandes" (worth ≤ posted)]
  | .wholeEnforcement .. => .bottom
  | .disputed => fact correspondingSource "Umfang der Sicherheitsleistung ist streitig" .disputed
  | .unknown => gap correspondingSource "Sicherheitsleistung in Höhe des Werts gerade dieses Pfandgegenstands"]

def lienFindings (p : Lien) : List (Branch String) :=
  let r := p.object.lease
  [branch "land-lien" "attachability" "Die Sache ist pfändbar oder von der besonderen landwirtschaftlichen Erweiterung erfasst."
    r [attachableSource] p.attachable,
   branch "land-lien" "lien-arising" "Für die bezeichnete Forderung entsteht das Verpächterpfandrecht an der zugeordneten Sache oder Frucht."
    r [lienSource,attachableSource] p.arises,
   branch "land-lien" "future-compensation" "Das Pfandrecht kann für die als künftig festgestellte Entschädigungsforderung nicht geltend gemacht werden."
    r [futureSource] (.all [p.arises,p.claim.futureCompensation]),
   branch "land-lien" "may-enforce-as-to-claim" "Die Forderungsart sperrt nach § 592 Satz 2 die Geltendmachung des festgestellten Pfandrechts nicht."
    r [lienSource,futureSource] p.enforceableBeforeAdditionalLimits]

def removalFindings (p : Lien) (m : Removal) (w : RecoveryWindow) : List (Branch String) :=
  let r := p.object.lease
  let emit := fun id text g => branch "land-lien" id text r [correspondingSource] g
  [emit "lost-on-removal" "Durch Entfernung erlischt das Pfandrecht mangels einer Ausnahme." (m.lostOnRemoval p),
   emit "may-prevent-removal" "Der Verpächter darf eine rechtlich widerspruchsfähige Entfernung ohne Gericht verhindern." (m.mayPreventWithoutCourt p),
   emit "may-take-possession" "Beim festgestellten Auszug darf der Verpächter die dem Pfandrecht unterliegende Sache in Besitz nehmen."
      (m.mayTakePossessionDuringExit p),
   emit "may-reclaim" "Der Verpächter kann Herausgabe zur Zurückschaffung der entfernten Sache verlangen." (m.mayReclaim p w),
   emit "may-demand-possession" "Nach Auszug kann der Verpächter Überlassung des Besitzes an der entfernten Sache verlangen."
      (m.mayDemandPossessionAfterExit p w),
   emit "lost-after-one-month" "Das zunächst fortbestehende Pfandrecht erlischt einen Monat nach Kenntnis ohne rechtzeitige gerichtliche Geltendmachung."
      (.all [m.exceptionToLoss p,w.missed m p])]

def securityFindings (p : Lien) (s : AlternativeSecurity) : List (Branch String) :=
  let r := p.object.lease
  [branch "land-lien" "enforcement-averted" "Der Pächter wendet Geltendmachung des Verpächterpfandrechts durch geleistete Sicherheit ab."
    r [correspondingSource] (s.avertsEnforcement p),
   branch "land-lien" "individual-release" "Eine Sicherheit in Höhe des Werts befreit die einzelne Sache vom Verpächterpfandrecht."
    r [correspondingSource] (s.releasesIndividualItem p)]

namespace Examples
open PachtContracts.Examples (day parcel review)
open LandPachtUseChanges.Examples (link openBy)

private def farm : LandMatter := link "Schlepper E7"
private def rent : SecuredClaim := ⟨⟨parcel,"Pacht für Dezember"⟩,parcel.landlord,parcel.tenant,.existingFromPacht .yes⟩
private def regular : Lien := ⟨farm,rent,.tenantItem (.occurred (day 8)) .yes .yes,.yes,.yes,.other .yes⟩
private def protectedTool := {regular with normallyAttachable := .no,agriculturalException := .professionalEquipment .yes}
private def protectedAnimal := {protectedTool with agriculturalException := .professionalAnimal .yes}
private def fruit := {regular with object := link "Kartoffeln der Parzelle",origin := .pachtFruit (.occurred (day 7)) .yes}
private def future := {regular with claim := {rent with kind := .futureCompensationFromPacht .yes}}
private def removal : Removal := ⟨farm.matter,.yes,.occurred (day 10),.no,.no,.no,.no,.occurred (day 10)⟩
private def nextDate : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2027 1 13,0⟩
private def onCutoff : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2027 1 12,0⟩
private def later := {regular with object := link farm.matter.subject {review with asOf := nextDate}}
private def timeBeforeEnd : RecoveryWindow := ⟨farm.matter,.occurred (day 11),review.asOf,some onCutoff,.yes,.absent,.unknown⟩
private def expired := {timeBeforeEnd with assessmentTime := nextDate}
private def filed := {expired with judicialAssertion := .occurred (day 19),judicialAssertionForThisRecoveryClaim := .yes}
private def payment : AlternativeSecurity := ⟨farm.matter,rent.key,
  ⟨farm.matter,parcel.tenant,parcel.landlord,.occurred (day 12),.yes⟩,
  .individualItem 450000 450000 .yes⟩

set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

theorem lienUsesPreciseTenantItemFruitAndAgriculturalExpansion :
    regular.arises.established = true ∧ fruit.arises.established = true ∧
    {regular with origin := .tenantItem (.occurred (day 8)) .no .yes}.arises.established false = true ∧
    protectedTool.arises.established = true ∧ protectedAnimal.arises.established = true ∧
    {protectedTool with agricultureActuallyOperatedByTenant := .no}.arises.established false = true ∧
    openBy {protectedTool with agriculturalException := .unknown}.arises = true ∧
    future.arises.established = true ∧ future.enforceableBeforeAdditionalLimits.established false = true := by decide

theorem removalAndKnowledgeTriggerIndependentWaysToLoseLien :
    (removal.lostOnRemoval regular).established false = true ∧
    ({removal with landlordKnewOfRemoval := .yes}.lostOnRemoval regular).established = true ∧
    ({removal with removed := .absent}.mayPreventWithoutCourt regular).established = true ∧
    ({removal with removed := .absent,retainedItemsPlainlySufficient := .yes}.mayPreventWithoutCourt regular).established false = true ∧
    (removal.mayDemandPossessionAfterExit regular timeBeforeEnd).established = true ∧
    (expired.missed removal later).established = true ∧
    (removal.mayReclaim later expired).established false = true ∧
    (removal.mayReclaim later filed).established = true ∧
    (removal.mayReclaim later {filed with judicialAssertion := .occurred onCutoff}).established false = true ∧
    openBy (removal.mayReclaim later {expired with judicialAssertion := .unknown}) = true := by decide

theorem earlierRemovalCannotExtinguishLienInTheItemIntroducedLater :
    let beforeIntroduction := {removal with removed := .occurred (day 7),landlordKnewOfRemoval := .yes}
    let sameTimeAsIntroduction := {removal with removed := .occurred (day 8),landlordKnewOfRemoval := .yes}
    let beforeFruit := {removal with key := fruit.object.matter,removed := .occurred (day 6),landlordKnewOfRemoval := .yes}
    regular.arises.established = true ∧
    (beforeIntroduction.lostOnRemoval regular).established false = true ∧
    (beforeIntroduction.mayReclaim regular timeBeforeEnd).established false = true ∧
    (expired.missed beforeIntroduction later).established false = true ∧
    (beforeFruit.lostOnRemoval fruit).established false = true ∧
    openBy (sameTimeAsIntroduction.lostOnRemoval regular) = true := by decide

theorem actualSecurityOfItemValueChangesOnlyAlignedCollateral :
    (payment.releasesIndividualItem regular).established = true ∧
    ({payment with scope := .individualItem 449999 450000 .yes}.releasesIndividualItem regular).established false = true ∧
    openBy ({payment with claim := ⟨parcel,"Andere Forderung"⟩}.releasesIndividualItem regular) = true ∧
    ({payment with scope := .wholeEnforcement .yes}.avertsEnforcement regular).established = true ∧
    ({payment with scope := .wholeEnforcement .yes}.releasesIndividualItem regular).established false = true := by decide

private def demo (id description : String) (p : Lien) (findings : List (Branch String)) : PackageCase :=
  ⟨"LPP-" ++ id,description,findings,p.object.lease.asOf.tick?,[],
    ["Beurteilte Pfändbarkeit, rechtliche Zuordnung von Forderung und Pfandgegenstand sowie einschlägiger Frist oder Sicherheitsleistung werden als Prämissen ausgewiesen."]⟩

def cases : List PackageCase := [
  demo "EINGEBRACHTE-SACHE" "Die eingebrachte Sache gehört dem Pächter und ist pfändbar." regular (lienFindings regular),
  demo "FRUCHT-DIESER-PACHTSACHE" "Die Früchte stammen von der bezeichneten Pachtsache." fruit (lienFindings fruit),
  demo "KUENFTIGE-ENTSCHAEDIGUNG" "Die zugeordnete Entschädigung ist eine künftige Forderung." future (lienFindings future),
  demo "LANDWIRTSCHAFTSAUSNAHME-SACHE" "Beruflich benötigtes Betriebsmittel eines landwirtschaftlich tätigen Pächters." protectedTool (lienFindings protectedTool),
  demo "LANDWIRTSCHAFTSAUSNAHME-TIER" "Für die Erwerbstätigkeit benötigtes Tier eines tatsächlich landwirtschaftlich tätigen Pächters." protectedAnimal (lienFindings protectedAnimal),
  demo "AUSNAHME-AUSSERHALB-LANDWIRTSCHAFT" "Der Pächter betreibt keine Landwirtschaft." protectedTool
    (lienFindings {protectedTool with agricultureActuallyOperatedByTenant := .no}),
  demo "PFANDUMFANG-OFFEN" "Ob die geschützte Sache unter eine der zwei verwiesenen Fallgruppen fällt, ist ungeklärt." protectedTool
    (lienFindings {protectedTool with agriculturalException := .unknown}),
  demo "ENTFERNUNG-BEKANNT" "Bekannte und ausdrücklich unwidersprochene Entfernung." regular
    (removalFindings regular {removal with landlordKnewOfRemoval := .yes} timeBeforeEnd),
  demo "ENTFERNUNG-VOR-EINBRINGUNG" "Die bezeichnete Entfernung liegt vor der Einbringung der späteren Pfandsache. Sie löst weder Erlöschen noch die Rückforderungsfrist aus."
    regular (removalFindings regular {removal with removed := .occurred (day 7),landlordKnewOfRemoval := .yes} timeBeforeEnd),
  demo "SELBSTHILFE-BEIM-AUSZUG" "Auszug mit unmittelbar bevorstehender Entfernung. Geeignete Sicherheit verbleibt nicht." regular
    (removalFindings regular {removal with removed := .absent} timeBeforeEnd),
  demo "ENTFERNUNG-OHNE-KENNTNIS" "Beim Auszug wurde die Pfandsache ohne damalige Kenntnis entfernt. Gesetzlicher Ablauf noch nicht erreicht." regular
    (removalFindings regular removal timeBeforeEnd),
  demo "MONAT-OHNE-KLAGE" "Frist seit Kenntnis abgelaufen. Gerichtliche Geltendmachung fehlt nach vollständiger Prüfung." later
    (removalFindings later removal expired),
  demo "RECHTZEITIGE-KLAGE" "Der konkrete Herausgabeanspruch wurde noch vor der ersten Zeitmarke nach Fristablauf gerichtlich geltend gemacht." later
    (removalFindings later removal filed),
  demo "GERICHTLICHE-GELTENDMACHUNG-OFFEN" "Der Ablauf ist rechtlich bestimmt, die gerichtliche Geltendmachung ungeklärt." later
    (removalFindings later removal {expired with judicialAssertion := .unknown}),
  demo "EINZELNE-SACHE-BEFREIT" "Sicherheit genau zum Wert der einzelnen Pfandsache ist erbracht." regular (securityFindings regular payment),
  demo "WERT-VERFEHLT" "Die Sicherheit liegt einen Cent unter dem Wert der einzelnen Pfandsache." regular
    (securityFindings regular {payment with scope := .individualItem 449999 450000 .yes}),
  demo "SICHERHEIT-GEGEN-GELTENDMACHUNG" "Die tatsächlich geleistete Sicherheit deckt die Geltendmachung im konkreten Umfang ab." regular
    (securityFindings regular {payment with scope := .wholeEnforcement .yes})]

end Examples

def package : Package := ⟨"land-pacht-lien","Verpächterpfandrecht nach § 592 BGB",Examples.cases⟩

end GermanLegalLean.BGB.LandPachtLien
