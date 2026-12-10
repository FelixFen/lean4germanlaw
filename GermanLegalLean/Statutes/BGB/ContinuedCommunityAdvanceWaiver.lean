import GermanLegalLean.Statutes.BGB.ContinuedCommunityTestamentaryConsent
import GermanLegalLean.Statutes.BGB.ContinuedCommunityAssets
import GermanLegalLean.Statutes.BGB.InheritanceWaiverChangesAndGrants

namespace GermanLegalLean.BGB.ContinuedCommunityAdvanceWaiver

open FamilySupport CommunityAssetHoldings ContinuedCommunityEntry ContinuedCommunityAssets
open ContinuedCommunityTestamentaryConsent (WaiverKey ConsentInstrument DeclaringPerson ConsentTarget AttemptedWithdrawal)
open ContinuedCommunityExclusion (ExclusionRecord)
open InheritanceWaiverEffects (ExtensionTerm)

abbrev conclusionSource := "bgb.1517.1.1.ante-mortem-waiver-of-the-continued-community-share-requires-other-spouses-consent"
abbrev rescissionSource := "bgb.1517.1.1.rescission-of-that-waiver-also-requires-other-spouses-consent"
abbrev notarizedSource := "bgb.1517.1.2.corresponding-notarial-recording-of-the-other-spouses-consent"
abbrev irrevocableSource := "bgb.1517.1.2.corresponding-irrevocability-of-the-other-spouses-consent"
abbrev waiverRulesSource := "bgb.1517.2.1.corresponding-application-of-inheritance-waiver-rules"

inductive PriorCommunity where
  | existing (community : Community)
  | planned (community : Community) (contractLegallyCanReferToThisFutureCommunity : Evidence)
  deriving Repr

def PriorCommunity.community : PriorCommunity → Community
  | .existing g | .planned g _ => g

def PriorCommunity.bound (r : PriorCommunity) (conclusion : Tick) : Guard :=
  let g := r.community
  match r with
  | .existing _ => .all [g.active conclusionSource,
      .check "Die beurteilte frühere eheliche Gütergemeinschaft bestand bei dem konkreten Abschluss" (g.reviewedAt == conclusion)]
  | .planned _ reviewed => .all [g.active conclusionSource,
      fact conclusionSource "Die konkrete vorauswirkende Vereinbarung erfasst die rechtlich bestimmte erst später entstehende Gütergemeinschaft" reviewed]

structure WaiverConsent where
  actual : ConsentInstrument
  representationWasLegallyPermissibleForThisConsent : Evidence := .unknown
  beforeErbfallWithinSameTick : Evidence := .unknown
  appliesDespiteReceiptAfterOpening : Evidence := .unknown
  deriving Repr

def WaiverConsent.personallyOrThroughPermittedAgent (r : WaiverConsent) : Guard :=
  match r.actual.madeBy with
  | .representative agent => .all [
    .check "Der für die andere Eheperson handelnde Vertreter ist ermittelt" (!agent.isEmpty && agent != r.actual.purportedSpouse),
    fact waiverRulesSource "Die Vertretung bei dieser konkret zugeordneten Zustimmung ist nach den hier einschlägigen sonstigen Vorschriften zulässig"
      r.representationWasLegallyPermissibleForThisConsent]
  | _ => r.actual.personallyDeclared conclusionSource

def WaiverConsent.operative (r : WaiverConsent) (key : WaiverKey) (other : String) (through : Tick) : Guard :=
  .all [r.actual.matches (.waiverContract key) other conclusionSource,r.personallyOrThroughPermittedAgent,
    r.actual.isNotarized notarizedSource,r.actual.received through conclusionSource]

def WaiverConsent.earlierOrOtherwiseAppliesToOpening (r : WaiverConsent) (d : DeathOfSpouse) : Guard :=
  match r.actual.receivedOrOtherwiseEffective.time,d.died.time with
  | some received,some opening =>
    if received < opening then .top
    else if received == opening then .any [
      fact conclusionSource "Die konkrete Zustimmung wurde bei gleicher Zeitmarke vor dem Erbfall wirksam" r.beforeErbfallWithinSameTick,
      fact conclusionSource "Rechtlich trägt auch die gleich markierte, möglicherweise erst nach dem Erbfall wirksame Zustimmung diese Vereinbarung"
        r.appliesDespiteReceiptAfterOpening]
    else fact conclusionSource "Rechtlich trägt in genau diesem Fall auch die erst nach dem Erbfall wirksame Zustimmung diese Vereinbarung"
      r.appliesDespiteReceiptAfterOpening
  | _,_ => gap conclusionSource "Wirksamkeitsdatum der konkreten Zustimmung ist auf den maßgeblichen Tod bezogen"

inductive ConsentFile where
  | found (consent : WaiverConsent)
  | noAfterReview (legallySufficientConsentRuledOut : Evidence)
  | unknown | disputed

def ConsentFile.applies (r : ConsentFile) (key : WaiverKey) (other : String) (through : Tick) : Guard :=
  match r with
  | .found a => a.operative key other through
  | .noAfterReview .yes => .bottom
  | .noAfterReview .disputed | .disputed => fact conclusionSource "Die wirksame Zustimmung zum konkret bezeichneten Vertrag ist streitig" .disputed
  | _ => gap conclusionSource "Die für diesen konkreten Vertrag erforderliche Zustimmung des anderen Ehegatten ist überprüft"

structure Waiver where
  community : PriorCommunity
  otherSpouse : String
  contract : InheritanceWaiverFormation.Review
  share : String
  cancels : Option String
  concerningShareOfContinuationOccurringAtThisSpousesDeath : Evidence := .unknown
  legallyAlsoDescendsFromOtherSpouse : Evidence := .unknown
  consent : ConsentFile
  concludedBeforeConfirmedDeathWithinSameTick : Evidence := .unknown

def Waiver.key (r : Waiver) : WaiverKey :=
  let c := r.contract.contract
  let g := r.community.community
  ⟨g.marriage,g.agreement.contract.id,c.review.testator,c.party,c.document,r.share,r.cancels,c.concluding.name,c.concluding.atTime⟩

def Waiver.matter (r : Waiver) (source : String) : Guard :=
  let c := r.contract.contract
  let g := r.community.community
  .all [r.community.bound c.concluding.atTime,
    .check "Beide konkrete Ehegatten, gemeinsam Verzichtender, Anteil und die Art des Vertrags sind bezeichnet"
      (g.marriage.contains c.review.testator && g.marriage.contains r.otherSpouse &&
        c.review.testator != r.otherSpouse && !g.marriage.contains c.party && !r.share.isEmpty &&
        c.interest == .statutoryInheritance && (match c.kind,r.cancels with
        | .conclude,none => true
        | .cancel,some earlier => !earlier.isEmpty && earlier != c.document
        | _,_ => false)),
    fact source "Der konkrete Vertrag erfasst den Anteil an der Fortsetzung für den Fall der Auflösung der Ehe durch den Tod genau dieses Vertragspartners"
      r.concerningShareOfContinuationOccurringAtThisSpousesDeath,
    fact source "Der bezeichnete Abkömmling stammt rechtlich auch vom anderen Ehegatten ab" r.legallyAlsoDescendsFromOtherSpouse,
    (match r.contract.family with
     | some family => .all [family.eligible c.key,
       match family.relation with
       | .descendant .. => .top
       | .unknown => gap source "Der vertragsschließende Ehegatte ist rechtlicher Vorfahr des gemeinsamen Abkömmlings"
       | .disputed => fact source "Die gemeinsame Abstammung ist für den Verzicht oder seine Aufhebung streitig" .disputed
       | _ => .bottom]
     | none => gap source "Die rechtliche Abstammung vom konkret vertragsschließenden Ehegatten ist belegt")]

def Waiver.reusedContractReview (r : Waiver) (beforeWithinSameTick : Evidence) : InheritanceWaiverFormation.Review :=
  let c := r.contract.contract
  match c.review.knownOpening with
  | some event =>
    if event.established == .yes && event.atTime == c.concluding.atTime && event.name != c.concluding.name &&
        !event.name.isEmpty && beforeWithinSameTick == .yes then
      {r.contract with contract.review.knownOpening := none}
    else r.contract
  | none => r.contract

def Waiver.conclusionTiming (r : Waiver) (externalOrder : Evidence) : Guard :=
  let c := r.contract.contract
  match c.review.knownOpening with
  | some opening =>
    if opening.established == .yes && opening.atTime == c.concluding.atTime then
      if opening.name == c.concluding.name && c.concluding.established == .yes then
        fact conclusionSource "Der bestätigte Tod und der bestätigte Vertragsschluss teilen widersprüchlich dieselbe Ereigniskennung" .disputed
      else if r.concludedBeforeConfirmedDeathWithinSameTick == .yes && externalOrder == .no ||
          r.concludedBeforeConfirmedDeathWithinSameTick == .no && externalOrder == .yes then
        fact conclusionSource "Die beiden Zeitakten widersprechen sich zur Reihenfolge von Vertragsschluss und Tod innerhalb derselben Marke" .disputed
      else if externalOrder != .unknown then fact conclusionSource "Der konkrete Vertragsschluss ging dem bestätigten Todesfall innerhalb derselben Marke voran" externalOrder
      else fact conclusionSource "Der Vertragsschluss ging dem bestätigten Todesfall innerhalb derselben Marke voran" r.concludedBeforeConfirmedDeathWithinSameTick
    else .top
  | none => .top

def Waiver.effective (r : Waiver) (sameTickEvidence : Evidence := .unknown) : Guard :=
  let chrono := r.conclusionTiming sameTickEvidence
  .all [r.matter conclusionSource,chrono,
  (r.reusedContractReview (if chrono.established then .yes else .unknown)).ordinaryWaiver .statutoryInheritance,
  r.consent.applies r.key r.otherSpouse r.contract.contract.review.asOf]

def Waiver.consentIrrevocable (r : Waiver) : Guard := .all [r.matter conclusionSource,
  r.consent.applies r.key r.otherSpouse r.contract.contract.review.asOf]

def Waiver.laterWithdrawalIneffective (r : Waiver) (attempt : AttemptedWithdrawal) : Guard := .all [
  r.consentIrrevocable,
  match r.consent with
  | .found a => attempt.afterConsent a.actual r.contract.contract.review.asOf irrevocableSource
  | _ => gap irrevocableSource "Der spätere Widerruf ist einer tatsächlich wirksam erklärten Zustimmung zugeordnet"]

structure Rescission where
  original : Waiver
  change : Waiver
  proportionalExtent : InheritanceWaiverChangesAndGrants.Extent

def Rescission.correspondingSection2351 (r : Rescission) : Guard :=
  let original := r.original.contract.contract
  let change := r.change.contract.contract
  let certifiedDeath := (change.review.knownOpening.filter (·.established == .yes)).or
    (r.original.contract.contract.review.knownOpening.filter (·.established == .yes))
  .all [r.proportionalExtent.determined,
    .check "Die Aufhebung betrifft denselben ursprünglichen Vertragspartner und denselben betroffenen Anteil"
      (original.review.estate == change.review.estate && original.review.testator == change.review.testator &&
        original.party == change.party && original.interest == change.interest && change.kind == .cancel),
    CompulsoryShareDeprivation.strictlyBefore original.concluding change.concluding rescissionSource
      "Wirksamer früherer Verzicht und späterer Aufhebungsvertrag sind als getrennte Vorgänge zeitlich geordnet",
    (match original.review.knownOpening,change.review.knownOpening with
     | some old,some newer =>
       if old.established == .yes && newer.established == .yes && (old.name != newer.name || old.atTime != newer.atTime) then
         fact rescissionSource "Dem Tod desselben früheren Vertragspartners sind in den eigenständigen Akten widersprüchliche Daten zugeordnet" .disputed
       else .top
     | _,_ => .top),
    (match certifiedDeath with
     | some opening =>
       if change.concluding.atTime == opening.atTime && change.concluding.name != opening.name then
         fact rescissionSource "Die Aufhebung wurde innerhalb derselben Marke vor dem bestätigten Erbfall geschlossen"
           r.change.concludedBeforeConfirmedDeathWithinSameTick
       else CompulsoryShareDeprivation.strictlyBefore change.concluding opening rescissionSource
         "Bei belegtem Tod muss die Aufhebung noch vor dem konkret zugeordneten Erbfall vereinbart sein"
     | none => .top),
    (r.change.reusedContractReview r.change.concludedBeforeConfirmedDeathWithinSameTick).satisfiesFormAndPartyRequirements]

def Rescission.effective (r : Rescission) : Guard := .all [
  r.original.effective,r.change.matter rescissionSource,r.change.conclusionTiming .unknown,r.correspondingSection2351,
  .check "Der neue Vertrag erfasst denselben Anteil und dasselbe konkret bezeichnete Eheverhältnis des ursprünglichen Verzichts"
    (r.original.key.marriage == r.change.key.marriage && r.original.key.agreement == r.change.key.agreement &&
      r.original.share == r.change.share && r.change.cancels == some r.original.key.contract && r.original.otherSpouse == r.change.otherSpouse),
  r.change.consent.applies r.change.key r.change.otherSpouse r.change.contract.contract.review.asOf]

inductive RescissionFile where
  | found (change : Rescission) (stillAppliesAtEffectTime : Evidence)
  | noneAfterReview (fullyChecked : Evidence)
  | unknown | disputed

def RescissionFile.wholeRelease (r : RescissionFile) (original : Waiver) (d : DeathOfSpouse) : Guard :=
  match r with
  | .found change legal =>
    if change.original.key != original.key then
      gap rescissionSource "Eine etwaige Aufhebung ist an genau den ursprünglichen Verzicht dieser Person gebunden"
    else .all [change.effective,
      fact rescissionSource "Der zugeordnete Aufhebungsvertrag ist beim gesetzlich einschlägigen Erbfall noch wirksam" legal,
      match d.died.time with
      | some whenDied =>
        if change.change.key.conclusionAt == whenDied then
          fact rescissionSource "Beim selben Zeitstempel ging der Aufhebungsvertrag dem konkreten Erbfall voran"
            change.change.concludedBeforeConfirmedDeathWithinSameTick
        else .check "Der Aufhebungsvertrag liegt vor der konkreten Entstehung der Fortsetzung"
          (change.change.key.conclusionAt < whenDied)
      | none => gap rescissionSource "Der Abschluss des Aufhebungsvertrags und der Eintritt der Fortsetzung sind zeitlich bestimmt",
      (match change.proportionalExtent with
       | .unknown => gap rescissionSource "Die Aufhebung erfasst nach geklärter Auslegung den ganzen geprüften Verzicht"
       | .disputed => fact rescissionSource "Die Reichweite des wirksam aufgehobenen Verzichts ist streitig" .disputed
       | _ => .check "Die geprüfte Aufhebung bezieht sich auf den gesamten geltend gemachten Anteilverzicht" change.proportionalExtent.full),
      match change.change.consent with
      | .found a => a.earlierOrOtherwiseAppliesToOpening d
      | _ => gap rescissionSource "Die tatsächliche Zustimmung zur Aufhebung ist zeitlich dem maßgeblichen Erbfall zugeordnet"]
  | .noneAfterReview .yes => .bottom
  | .noneAfterReview .disputed | .disputed => fact rescissionSource "Eine möglicherweise wirksame Aufhebung der Verzichtsvereinbarung ist streitig" .disputed
  | _ => gap rescissionSource "Ein Aufhebungsvertrag ist für den beurteilten Verzicht bis zum konkreten Erbfall geprüft"

inductive Purpose where
  | express (legallyAppliesToThisShareAndOpening : Evidence)
  | benefitsNamedPersonInDoubt (person : String) (remainingLegalDoubtAfterInterpretation : Evidence)
      (personActuallyBenefitsInRelevantPosition : Evidence)
  | benefitsOtherDescendantOrSpouseInDoubt (person : String) (remainingLegalDoubtAfterInterpretation : Evidence)
      (personActuallyBenefitsInRelevantPosition : Evidence)
  | unknown | disputed

def Purpose.operative (p : Purpose) (r : Waiver) (c : ActiveContinuation) : Guard :=
  let d := c.review.death
  let independent := fun who => .check "Die bezeichnete andere begünstigte Person ist von den Vertragsparteien verschieden"
    (!who.isEmpty && who != r.key.descendant && who != d.whoDied)
  match p with
  | .express verified => fact waiverRulesSource "Die eindeutige Auslegung des Vertrags erfasst diesen konkreten Erbfall und Anteil" verified
  | .benefitsNamedPersonInDoubt person doubt actual => .all [independent person,
    fact waiverRulesSource "Nach rechtlich durchgeführter Auslegung bleibt die Bedingung der Begünstigung der benannten Person zweifelhaft" doubt,
    fact waiverRulesSource "Die bezeichnete Person gelangt in entsprechend geprüfter Stellung beim konkreten Erbfall tatsächlich zur Begünstigung" actual]
  | .benefitsOtherDescendantOrSpouseInDoubt person doubt actual => .all [independent person,
    .any [.check "Begünstigt ist der andere Ehegatte des verstorbenen Vertragspartners" (person == d.survivor),
      (match c.review.roster.record person with
       | some p => fact waiverRulesSource "Begünstigter ist ein anderer rechtlicher Abkömmling des verstorbenen Vertragspartners"
           p.legallyDescendsFromDeceased
       | none => gap waiverRulesSource "Die im konkreten begünstigten Kreis bezeichnete Person ist als anderer Abkömmling rechtlich eingeordnet")],
    fact waiverRulesSource "Nach Auslegung bleibt die rechtliche Begünstigung weiterer Abkömmlinge oder des überlebenden Ehegatten in Zweifel" doubt,
    fact waiverRulesSource "Der geprüfte Verzicht kommt im sachlich zugeordneten Umfang dieser konkret bezeichneten Person zugute" actual]
  | .unknown => gap waiverRulesSource "Eindeutige oder nach entsprechender gesetzlicher Zweifelsregel maßgebliche Vertragsbedeutung ist ermittelt"
  | .disputed => fact waiverRulesSource "Die Zweckbestimmung des beurteilten Verzichts ist streitig" .disputed

structure AtOpening where
  waiver : Waiver
  continued : ActiveContinuation
  wholeExclusion : ExclusionRecord
  purpose : Purpose
  rescission : RescissionFile
  concludedBeforeOpeningWithinSameTick : Evidence := .unknown
  otherwiseContinuedToTheOpening : Evidence := .unknown

def AtOpening.bound (r : AtOpening) : Guard :=
  let d := r.continued.review.death
  let k := r.waiver.key
  let a := r.waiver.contract.contract.review
  if k.marriage != d.former.marriage || k.agreement != d.former.agreement.contract.id then
    gap conclusionSource "Der Verzicht betrifft gerade die Fortsetzung nach dem Tod des konkret vertragsschließenden Ehegatten"
  else if a.testator == d.survivor && r.waiver.otherSpouse == d.whoDied then .bottom
  else if a.testator != d.whoDied || a.estate != d.estateId || r.waiver.otherSpouse != d.survivor then
    gap conclusionSource "Der konkreten Vereinbarung sind derselbe Erbfall, Nachlass und die im Vertrag bezeichneten Rollen zugeordnet"
  else .all [
    r.waiver.effective r.concludedBeforeOpeningWithinSameTick,r.continued.opened,.deny (r.wholeExclusion.effective d),
    fact waiverRulesSource "Die Vereinbarung ist unter den sonst konkret geprüften Umständen bis zum Erbfall wirksam geblieben"
      r.otherwiseContinuedToTheOpening,
    (match d.died.time with
     | some died =>
       if k.conclusionAt == died then fact conclusionSource "Der konkrete Vertrag wurde innerhalb der Marke noch vor dem maßgeblichen Tod geschlossen"
         r.concludedBeforeOpeningWithinSameTick
       else .check "Der konkrete Vertrag wurde vor dem maßgeblichen Tod geschlossen" (k.conclusionAt < died)
     | none => gap conclusionSource "Vertragsschluss und ursprünglicher Tod sind einander zeitlich zugeordnet"),
    (match a.knownOpening,d.died.time with
     | some recorded,some died =>
       if recorded.established == .yes && recorded.atTime != died then
         fact conclusionSource "Die Akte nennt für den Tod des vertragsschließenden Ehegatten zwei verschiedene bestätigte Zeitpunkte" .disputed
       else .top
     | _,_ => .top),
    match r.waiver.consent with
    | .found a => .all [a.earlierOrOtherwiseAppliesToOpening d,
      a.actual.receivedOrOtherwiseEffective.byCutoff conclusionSource "Die Zustimmung war bis zum Bewertungszeitpunkt wirksam erklärt" d.assessedAt]
    | _ => gap conclusionSource "Die rechtliche Zustimmung zum bezeichneten Verzicht gehört zum geprüften Erbfall"]

def AtOpening.excludesShare (r : AtOpening) : Guard := .all [
  r.bound,r.purpose.operative r.waiver r.continued,
  (match r.continued.review.roster.record r.waiver.key.descendant with
   | some named => r.continued.review.roster.eligible r.continued.review.death named
   | none => gap waiverRulesSource "Die verzichtende Person käme ohne den konkret beurteilten Verzicht als Teilnehmer in Betracht"),
  .deny (r.rescission.wholeRelease r.waiver r.continued.review.death),
  (match r.rescission with
   | .found change _ =>
     if change.effective.established && !change.proportionalExtent.full then
       gap waiverRulesSource "Bei konkret belegter Teilaufhebung muss der weiterhin erfasste einzelne Anteilsumfang getrennt bestimmt werden"
     else .top
   | _ => .top)]

structure ExtendedDescendant where
  original : WaiverKey
  person : String
  share : String
  legallyDescendsFromWaiverParty : Evidence := .unknown
  terms : ExtensionTerm
  deriving Repr

def ExtendedDescendant.excludes (e : ExtendedDescendant) (r : AtOpening) : Guard := .all [
  r.excludesShare,
  .check "Die mögliche gesetzliche Erstreckung betrifft denselben Verzicht und einen davon verschiedenen Abkömmling"
    (e.original == r.waiver.key && e.person != r.waiver.key.descendant && e.share == r.waiver.share && !e.person.isEmpty),
  fact waiverRulesSource "Die konkret hinzutretende Person stammt rechtlich vom verzichtenden Abkömmling ab" e.legallyDescendsFromWaiverParty,
  (match r.continued.review.roster.record e.person with
   | some person => .all [person.identified r.continued.review.death,
       fact waiverRulesSource "Die konkret erfasste Person stammt von beiden Ehegatten ab" person.legallyDescendsFromDeceased,
       fact waiverRulesSource "Die konkret erfasste Person ist auch rechtlicher Abkömmling des überlebenden Ehegatten" person.legallyDescendsFromSurvivor]
   | none => gap waiverRulesSource "Die Person der möglichen Erstreckung ist in dieser Familie rechtlich zugeordnet"),
  e.terms.defaultRule]

def Waiver.rules (r : Waiver) (attempt : Option AttemptedWithdrawal := none) : List (Branch String) :=
  let subject := r.key.contract ++ " / " ++ r.key.descendant
  let time := match r.consent with
    | .found confirmed => confirmed.actual.receivedOrOtherwiseEffective.time
    | _ => none
  [emit "satzweise-zustimmung-zum-anteilsverzicht" subject
     "Der rechtlich erfasste Vertrag über den künftigen Anteil an der Fortsetzung ist mit der besonderen Zustimmung des anderen Ehegatten wirksam."
     [conclusionSource,waiverRulesSource] r.effective time,
   emit "wirksame-notarielle-zustimmung-zum-anteilsvertrag-ist-unwiderruflich" subject
     "Die konkrete Zustimmung ist in entsprechender Anwendung der Sätze 2 und 3 notariell beurkundet und unwiderruflich."
     [notarizedSource,irrevocableSource] r.consentIrrevocable time,
   emit "spaeterer-widerruf-der-anteilsvertragszustimmung-wirkt-nicht" subject
     "Der später rechtlich zugeordnete Versuch, gerade diese wirksam erklärte Zustimmung zu widerrufen, bleibt ohne Erfolg."
     [irrevocableSource] (attempt.elim (gap irrevocableSource "Ein späterer konkret zugeordneter Widerrufsversuch ist geprüft")
       r.laterWithdrawalIneffective) (attempt.map (·.attempted.atTime))]

def Rescission.rule (r : Rescission) : Branch String :=
  emit "wirksame-aufhebung-des-konkret-bezeichneten-anteilsverzichts" (r.change.key.contract ++ " / " ++ r.original.key.contract)
    "Der Aufhebungsvertrag für den konkret bezeichneten Verzicht ist im gesetzlich geprüften Umfang mit eigener Zustimmung des anderen Ehegatten wirksam."
    [rescissionSource,waiverRulesSource] r.effective (some r.change.key.conclusionAt)

def AtOpening.rules (r : AtOpening) (extension : Option ExtendedDescendant := none) : List (Branch String) :=
  let d := r.continued.review.death
  let label := r.waiver.key.descendant ++ " / " ++ r.waiver.share
  [emit "rechtswirksamer-vorweggenommener-verzicht-erfasst-diesen-fortsetzungsanteil" label
    "Im konkreten Erbfall erfasst der wirksame, entsprechend ausgelegte Verzicht genau den bezeichneten Anteil an der Fortsetzung. Die Erbfolge aus dem privaten Nachlass wird eigenständig beurteilt."
    [conclusionSource,waiverRulesSource] r.excludesShare d.died.time,
   emit "verzicht-erstreckt-sich-auf-den-konkret-zugeordneten-weiteren-abkoemmling" (extension.map (·.person) |>.getD label)
    "Der entsprechende Verzicht erfasst im gesetzlich zugeordneten Umfang den bezeichneten Abkömmling des Verzichtenden."
    [waiverRulesSource,InheritanceWaiverEffects.descendantsSource] (extension.elim
      (gap waiverRulesSource "Eine entsprechende Erstreckung auf einen konkreten weiteren Abkömmling wird geprüft") (·.excludes r)) d.died.time]

end GermanLegalLean.BGB.ContinuedCommunityAdvanceWaiver
