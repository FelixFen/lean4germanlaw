import GermanLegalLean.Statutes.BGB.FamilySupport
import GermanLegalLean.Statutes.BGB.Form

namespace GermanLegalLean.BGB.MarriageContracts

open FamilySupport
open MarriageImpediments (Key)
open KinshipAndParentage (Event)

abbrev contractualFreedomSource := "bgb.1408.1.1.spouses-can-regulate-matrimonial-property-by-contract"
abbrev laterChangeSource := "bgb.1408.1.1.spouses-may-end-or-change-regime-after-wedding"
abbrev pensionSource := "bgb.1408.2.1.apply-pension-equalization-sections-6-and-8"
abbrev obsoleteSource := "bgb.1409.1.no-constitutive-reference-to-repealed-law"
abbrev foreignSource := "bgb.1409.1.no-constitutive-reference-to-foreign-law"
abbrev simultaneousSource := "bgb.1410.1.simultaneous-attendance-of-both-sides"
abbrev notarialSource := "bgb.1410.1.conclusion-in-the-notarial-record"

inductive MarriageTiming where
  | existing (couple : Couple)
  | intended (wedding : Event) (concernsExactlyThisIntendedMarriage : Evidence)
  | unknown | disputed
  deriving Repr

structure Contract where
  marriage : Key
  id : String
  signed : Event
  asOf : Tick
  timing : MarriageTiming
  pinnedDomesticLawApplies : Evidence := .unknown
  actualAgreementBetweenTheseSides : Evidence := .unknown
  deriving Repr

def Contract.joined (c : Contract) (source : String) : Guard := .all [
  .check "Ehevertrag und beide betroffenen Ehepersonen sind ermittelt"
    (!c.id.isEmpty && !c.marriage.marriage.isEmpty && !c.marriage.first.isEmpty &&
      !c.marriage.second.isEmpty && c.marriage.first != c.marriage.second),
  c.signed.byCutoff source "Die beiden Vertragserklärungen sind dem konkret abgeschlossenen Vertrag zugeordnet" c.asOf,
  fact source "Der Vertrag unterliegt bei dieser Regelungsfrage dem gepinnten inländischen Recht" c.pinnedDomesticLawApplies,
  fact source "Die beiden betroffenen Vertragsseiten haben sich über den bezeichneten Inhalt geeinigt"
    c.actualAgreementBetweenTheseSides]

def Contract.maritalContext (c : Contract) (source : String) : Guard :=
  match c.timing with
  | .existing couple => .all [couple.bound source,
    .check "Die Ehe besteht für dieselben Personen bei Abschluss und mit demselben Beobachtungshorizont"
      (couple.marriage == c.marriage && some couple.atTime == c.signed.time && couple.asOf == c.asOf)]
  | .intended wedding linked => .all [
    fact source "Die Vereinbarung ist auf die beabsichtigte Ehe gerade dieser beiden Personen bezogen" linked,
    match c.signed.time,wedding.time with
    | some signed,some married => .check "Die beabsichtigte Ehe wird erst nach dem konkret bezeichneten Abschluss geschlossen"
        (signed < married)
    | _,_ => .top]
  | .unknown => gap source "Bestehende oder konkret beabsichtigte Ehe ist dem Vertrag zugeordnet"
  | .disputed => fact source "Ehebezug dieser Vereinbarung ist streitig" .disputed

def Contract.covers (c : Contract) (source : String) : Guard := .all [c.joined source,c.maritalContext source]

def Contract.marriageInEffect (c : Contract) (source : String) (atTime : Tick) : Guard := .all [
  c.covers source,
  .check "Die Wirkung des Ehevertrags ist innerhalb des betrachteten Zeitraums einer Zeitmarke zugeordnet" (atTime ≤ c.asOf),
  match c.timing with
  | .existing _ => c.signed.byCutoff source "Der Vertrag ist bis zum Prüfzeitpunkt abgeschlossen" atTime
  | .intended wedding _ => wedding.byCutoff source "Die konkret beabsichtigte Ehe ist bis zum Prüfzeitpunkt geschlossen" atTime
  | .unknown => gap source "Ehe und Beginn der Wirkung der Vereinbarung sind ermittelt"
  | .disputed => fact source "Ehe oder ihr Beginn ist für diese Vereinbarung streitig" .disputed]

inductive Change where
  | excludeStatutory | endStatutory | modifyStatutory
  | limitGainEqualization | excludeGainEqualization
  | chooseCommunity | endCommunity | other (description : String)
  deriving BEq, Repr

def Change.afterWeddingChange : Change → Bool
  | .excludeStatutory | .endStatutory | .modifyStatutory | .limitGainEqualization | .excludeGainEqualization
  | .chooseCommunity | .endCommunity => true
  | _ => false

def Change.needsCourtConsent : Change → Bool
  | .limitGainEqualization | .excludeGainEqualization | .chooseCommunity | .endCommunity => true
  | _ => false

def Change.directCommunityChange : Change → Bool
  | .chooseCommunity | .endCommunity => true
  | _ => false

def Change.triggersSeparation : Change → Bool
  | .excludeStatutory | .endStatutory | .excludeGainEqualization | .endCommunity => true
  | _ => false

structure Terms where
  contract : String
  designatedPropertyTerms : String
  propertyRuleOfThisContract : Evidence := .unknown
  changes : List Change := []
  independentChangesFullyIdentified : Evidence := .unknown
  deriving Repr

def Terms.bound (t : Terms) (c : Contract) (source : String) : Guard := .all [
  c.covers source,.check "Ehevertrag und bezeichnete güterrechtliche Abrede sind verbunden"
    (t.contract == c.id && !t.designatedPropertyTerms.isEmpty),
  fact source "Die bezeichnete Abrede regelt gerade die güterrechtlichen Verhältnisse dieser Vertragspartner"
    t.propertyRuleOfThisContract]

def Terms.identifiedChange (t : Terms) (source description : String) (test : Change → Bool) : Guard :=
  if t.changes.any test then .top
  else match t.independentChangesFullyIdentified with
    | .yes => .check description false
    | .disputed => fact source description .disputed
    | _ => gap source description

def Terms.rules (t : Terms) (c : Contract) : List (Branch String) :=
  let subject := c.marriage.marriage ++ " / " ++ c.id ++ " / " ++ t.designatedPropertyTerms
  [emit "ehegatten-koennen-gueterrecht-durch-ehevertrag-regeln" subject
    "Die Ehegatten können die bezeichnete güterrechtliche Regelung durch Ehevertrag treffen."
    [contractualFreedomSource] (t.bound c contractualFreedomSource) c.signed.time,
   emit "gueterstand-auch-nach-eheschliessung-veraenderbar" subject
    "Für die Aufhebung oder Änderung eines Güterstands ist auch ein späterer Ehevertrag zulässig."
    [laterChangeSource] (.all [t.bound c laterChangeSource,
      match c.timing with
      | .existing _ => .top
      | .intended .. => .bottom
      | .unknown | .disputed => c.maritalContext laterChangeSource,
      t.identifiedChange laterChangeSource "Die bezeichnete Abrede ändert oder beendet einen Güterstand" Change.afterWeddingChange])
      c.signed.time]

inductive ReferenceFunction where
  | directlyDeterminesRegime
  | incorporatedPartiesOwnTerm (permittedAsSeparateDomesticTerm : Evidence)
  | seeksIndependentConflictOfLawsChoice
  | unknown | disputed
  deriving Repr

inductive ReferencedLaw where
  | stillCurrentDomestic
  | domesticNoLongerInForce
  | foreign
  deriving Repr

structure Referral where
  contract : String
  clause : String
  referencedCode : String
  legalKind : ReferencedLaw
  function : ReferenceFunction
  caseSpecificStatusOfThisLawEstablished : Evidence := .unknown
  deriving Repr

def Referral.restricts (r : Referral) (c : Contract) (source : String) (ofKind : ReferencedLaw → Bool) : Guard := .all [
  c.covers source,
  .check "Verweis und konkrete Fassung des referenzierten Rechts gehören zu dieser Vertragsklausel"
    (r.contract == c.id && !r.clause.isEmpty && !r.referencedCode.isEmpty),
  fact source "Die Fassung des referenzierten Rechts ist für den konkret bezeichneten Vorgang rechtlich eingeordnet"
    r.caseSpecificStatusOfThisLawEstablished,
  match r.function with
  | .directlyDeterminesRegime => .check "Der bezeichnete Güterstand wird unmittelbar nach der ausgewiesenen gesetzlichen Art bestimmt"
      (ofKind r.legalKind)
  | .incorporatedPartiesOwnTerm permitted =>
    if permitted == .yes then .bottom
    else if permitted == .disputed then fact source "Einordnung der übernommenen Vertragsklausel ist streitig" .disputed
    else gap source "Die Einordnung als eigenständige inländische Vertragsklausel ist geprüft"
  | .seeksIndependentConflictOfLawsChoice =>
    gap source "Wirkung der konkret gewählten kollisionsrechtlichen Rechtswahl und Reichweite des inländischen § 1409 sind gesondert zu beurteilen"
  | .unknown => gap source "Die rechtliche Funktion der Bezugnahme im Vertrag ist festgestellt"
  | .disputed => fact source "Die rechtliche Funktion der Bezugnahme ist streitig" .disputed]

def Referral.rules (r : Referral) (c : Contract) : List (Branch String) :=
  let subject := c.id ++ " / " ++ r.clause ++ " / " ++ r.referencedCode
  [emit "gueterstand-durch-ausser-kraft-getretenes-recht-nicht-bestimmbar" subject
    "Die bezeichnete Verweisung auf nicht mehr geltendes Recht kann den Güterstand nach § 1409 nicht bestimmen."
    [obsoleteSource] (r.restricts c obsoleteSource (fun k => match k with | .domesticNoLongerInForce => true | _ => false)) c.signed.time,
   emit "gueterstand-durch-auslaendisches-recht-nicht-bestimmbar" subject
    "Die bezeichnete inländische Verweisung zur Bestimmung des Güterstands auf ausländisches Recht ist von § 1409 erfasst."
    [foreignSource] (r.restricts c foreignSource (fun k => match k with | .foreign => true | _ => false)) c.signed.time]

structure Appearance where
  forSpouse : String
  actor : String
  session : String
  presentAt : Event
  declaredForThisSideInSameRecording : Evidence := .unknown
  deriving Repr

def Appearance.identified (a : Appearance) (c : Contract) (spouse session source : String) : Guard := .all [
  .check "Person oder Vertreter, Vertragsseite und Beurkundungssitzung sind der gleichen Erklärung zugeordnet"
    (a.forSpouse == spouse && !a.actor.isEmpty && a.session == session && !session.isEmpty),
  a.presentAt.byCutoff source "Die konkret bezeichnete Person war bei der gemeinsamen Beurkundung anwesend" c.asOf,
  fact source "Die bezeichnete Person gab die Erklärung dieser Vertragsseite in der Sitzung ab"
    a.declaredForThisSideInSameRecording]

structure JointRecording where
  contract : String
  session : String
  notary : String
  record : String
  first : Appearance
  second : Appearance
  declarationsDulyRecordedTogether : Evidence := .unknown
  deriving Repr

def JointRecording.together (r : JointRecording) (c : Contract) : Guard := .all [
  c.covers simultaneousSource,
  .check "Protokollierungssitzung betrifft genau diesen Vertrag" (r.contract == c.id),
  r.first.identified c c.marriage.first r.session simultaneousSource,
  r.second.identified c c.marriage.second r.session simultaneousSource,
  match r.first.presentAt.time,r.second.presentAt.time,c.signed.time with
  | some first,some second,some closing =>
    .check "Beide Seiten sind gleichzeitig am bezeichneten Abschluss beteiligt" (first == second && second == closing)
  | _,_,_ => gap simultaneousSource "Zeitgleiche Anwesenheit beider Erklärender bei Abschluss ist festgestellt"]

def JointRecording.recorded (r : JointRecording) (c : Contract) : Guard := .all [
  r.together c,
  .check "Notar und Niederschrift des konkret bezeichneten Ehevertrags sind ermittelt" (!r.notary.isEmpty && !r.record.isEmpty),
  fact notarialSource "Der konkrete Ehevertrag wurde von dem bezeichneten Notar ordnungsgemäß in einer gemeinsamen Niederschrift beurkundet"
    r.declarationsDulyRecordedTogether]

inductive FormRoute where
  | jointNotarial (record : JointRecording)
  | judicialSubstitute (contract protocol : String) (facts : Form.Facts) (substitutionCoversThisAgreement : Evidence)
  | separateNotarial (facts : Form.Facts)
  | clearlyMissing (closed : Evidence)
  | unknown | disputed
  deriving Repr

def FormRoute.satisfied (f : FormRoute) (c : Contract) : Guard :=
  match f with
  | .jointNotarial record => record.recorded c
  | .judicialSubstitute contract protocol proof accepted => .all [
    c.covers notarialSource,.check "Der gerichtlich protokollierte Vergleich betrifft gerade diesen Ehevertrag"
      (contract == c.id && !protocol.isEmpty),
    Form.courtSettlementSubstitution proof,
    fact notarialSource "Die gerichtliche Protokollierung ersetzt nach § 127a die gesetzliche Form in genau dieser Konstellation" accepted]
  | .separateNotarial _ | .clearlyMissing .yes => .bottom
  | .clearlyMissing .disputed | .disputed => fact notarialSource "Die gesetzliche Form des Ehevertrags ist streitig" .disputed
  | _ => gap notarialSource "Die gleichzeitige notarielle Niederschrift oder ein rechtlich bestätigter Ersatz ist belegt"

def FormRoute.rules (f : FormRoute) (c : Contract) : List (Branch String) :=
  let name := c.marriage.marriage ++ " / " ++ c.id
  [emit "beide-vertragsseiten-gleichzeitig-bei-abschluss-anwesend" name
    "Die beiden Vertragsseiten sind in der bezeichneten notariellen Sitzung bei Abschluss gleichzeitig anwesend."
    [simultaneousSource] (match f with
      | .jointNotarial r => r.together c
      | .separateNotarial _ | .clearlyMissing .yes => .bottom
      | _ => gap simultaneousSource "Gleichzeitige notarielle Anwesenheit beider Seiten ist für diesen Vorgang unmittelbar belegt")
    c.signed.time,
   emit "besondere-beurkundungsform-des-ehevertrags-erfuellt" name
    "Der bezeichnete Ehevertrag erfüllt die gesondert geprüfte gesetzliche Beurkundungsform."
    [notarialSource] (f.satisfied c) c.signed.time]

end GermanLegalLean.BGB.MarriageContracts
