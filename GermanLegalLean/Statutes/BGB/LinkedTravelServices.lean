import GermanLegalLean.Statutes.BGB.LinkedOnlineTravel
import GermanLegalLean.Statutes.BGB.PackageTravelChangeEvidence

namespace GermanLegalLean.BGB.LinkedTravelServices

open PackageTravelContracts (Trip ServiceFile ServiceType RegimeLimit TourismException fact gap)
open PackageTravelChangeEvidence (orderedAfter)
open LinkedOnlineTravel (ServiceContract ConfirmationReading evidenceTimeline)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev scopeSource := "bgb.651w.1.1.linked-services-for-same-trip-outside-package"
abbrev contactSource := "bgb.651w.1.1.1.single-contact-with-separate-selection"
abbrev paymentSource := "bgb.651w.1.1.1.a.separate-payment-of-each-service"
abbrev separatelySource := "bgb.651w.1.1.1.b.separate-payment-commitments"
abbrev targetedSource := "bgb.651w.1.1.2.targeted-mediation-and-twenty-four-hour-window"
abbrev introductionSource := "bgb.651w.1.2.mere-introduction-is-not-targeted-mediation"
abbrev exemptionsSource := "bgb.651w.1.3.corresponding-tourism-occasional-and-business-exceptions"
abbrev daySource := "bgb.651w.1.4.day-trip-exclusion-irrespective-of-price"

structure Case where
  trip : Trip
  combination : String
  mediator : String
  actsAsTrader : Evidence := .unknown
  specificallyExaminedCombinationIsAPackage : Evidence := .unknown
  limitations : RegimeLimit
  tourism : TourismException
  tourismScopeServices : Datum (List String) := .unknown
  deriving Repr

def Case.bound (c : Case) (source : String) : Guard := .all [
  c.trip.inScope source,
  .check "Zusammenstellung, Vermittler und Reisender sind bestimmt und gehören zu verschiedenen Rollen"
    (!c.combination.isEmpty && !c.mediator.isEmpty && c.mediator != c.trip.traveller),
  fact source "Der Vermittler handelt bei dieser Zusammenstellung als Unternehmer" c.actsAsTrader,
  .deny (fact scopeSource "Genau die betrachtete Zusammenstellung ist rechtlich eine Pauschalreise"
    c.specificallyExaminedCombinationIsAPackage)]

def Case.dayTripExcluded (c : Case) : Guard := .all [
  if c.limitations.trip == c.trip.id then .top
  else gap daySource "Ausnahmebeleg gehört genau zu dieser Reise",
  c.limitations.dayTrip.elapsedTravelSeconds.checked "Rechtlich festgestellte Dauer dieser Reise" [daySource] fun duration =>
    .check "Die Reise dauert weniger als 24 Stunden" (duration < 24 * 60 * 60),
  .deny (fact daySource "Diese konkrete Reise umfasst eine Übernachtung" c.limitations.dayTrip.includesOvernight)]

def Case.otherExceptions (c : Case) (services : ServiceFile) : Guard := .all [
  if c.limitations.trip == c.trip.id then .top
  else gap exemptionsSource "Ausnahmebeleg gehört zu der hier geprüften Zusammenstellung",
  .any [c.limitations.offer.excludes,c.limitations.business.excludes,
    .all [services.onlyOneMajorAndTourism c.trip,
      c.tourismScopeServices.checked "Leistungskennungen der Gesamtzusammenstellung für die Tourismuswertung" [exemptionsSource] fun scope =>
        let included := services.items.map (·.id)
        if services.completeForTheLegalQuestion == .yes && scope.Nodup && scope.length == included.length &&
            included.all (scope.contains ·) then c.tourism.minor c.trip
        else gap exemptionsSource "Tourismuswertung muss die genau bezeichnete im geprüften Weg einbezogene Zusammenstellung erfassen"]]]

def serviceTypes : List ServiceType := [.transport,.accommodation,.rental,.tourism]

def differentKinds (a b : ServiceContract) (t : Trip) : Guard :=
  .any (serviceTypes.flatMap (fun first =>
    (serviceTypes.filter (· != first)).map fun second =>
      Guard.all [a.performance.hasType t first,b.performance.hasType t second]))

def contractBound (s : ServiceContract) (c : Case) (source : String) : Guard := .all [
  s.bound c.trip source,
  fact source "Der im Vertrag bezeichnete Anbieter dieser Reiseleistung handelt als Unternehmer" s.providerActedAsTrader]

structure Encounter where
  combination : String
  mediator : String
  traveller : String
  identity : String
  salesOffice : String
  begins : Occurrence
  ends : Datum Tick
  singleVisitOrSingleContactEstablished : Evidence := .unknown
  deriving Repr

def Encounter.bound (e : Encounter) (c : Case) : Guard := .all [
  .check "Besuch oder Kontakt ist derselben Vertriebsstelle, Zusammenstellung und Person zugeordnet"
    (e.combination == c.combination && e.mediator == c.mediator && e.traveller == c.trip.traveller &&
      !e.identity.isEmpty && !e.salesOffice.isEmpty && !e.begins.name.isEmpty),
  e.begins.observed c.trip.asOf "Beginn des tatsächlich identifizierten Besuchs oder Kontakts" [contactSource],
  fact contactSource "Es liegt ein einziger Besuch in der Vertriebsstelle oder ein einziger Kontakt mit ihr vor"
    e.singleVisitOrSingleContactEstablished,
  e.ends.checked "Rechtlich maßgebliches Ende desselben Kontakts" [contactSource] fun finish =>
    .check "Der geprüfte Kontaktzeitraum liegt in nachvollziehbarer Reihenfolge bis zur Bewertung"
      (e.begins.atTime ≤ finish && finish ≤ c.trip.asOf)]

structure SeparateChoice where
  session : String
  contract : ServiceContract
  selected : Occurrence
  mediated : Occurrence
  separatelySelectedByTraveller : Evidence := .unknown
  separatelyMediatedByThisTrader : Evidence := .unknown
  separatePayment : Datum Occurrence := .unknown
  paymentSeparatelyForThisService : Evidence := .unknown
  separateCommitment : Datum Occurrence := .unknown
  commitmentSeparatelyForThisService : Evidence := .unknown
  deriving Repr

def SeparateChoice.bound (s : SeparateChoice) (e : Encounter) (c : Case) : Guard := .all [
  contractBound s.contract c contactSource,
  .check "Vermittelter Vertrag mit einem anderen Unternehmer und Auswahl gehören zu diesem Kontakt"
    (s.session == e.identity && s.contract.provider != c.mediator && !s.selected.name.isEmpty && !s.mediated.name.isEmpty),
  s.selected.observed c.trip.asOf "Reisender trifft eine getrennte Auswahl dieser Reiseleistung" [contactSource],
  s.mediated.observed c.trip.asOf "Konkreter Vorgang der Vermittlung ist tatsächlich festgestellt" [contactSource],
  fact contactSource "Leistung wurde aus rechtlicher Sicht getrennt ausgewählt" s.separatelySelectedByTraveller,
  fact contactSource "Dieser Vertrag wurde anlässlich dieses Kontakts vom Vermittler eigenständig vermittelt"
    s.separatelyMediatedByThisTrader,
  e.ends.checked "Zeitlicher Umfang dieses nachgewiesenen Kontakts" [contactSource] fun finish =>
    .check "Auswahl und Vermittlung liegen im selben Kontakt und der zugeordnete Vertrag schließt bei oder nach diesen Vorgängen"
      (e.begins.atTime ≤ s.selected.atTime && s.selected.atTime ≤ finish && e.begins.atTime ≤ s.mediated.atTime &&
        s.mediated.atTime ≤ finish && s.selected.atTime ≤ s.contract.concluded.atTime && s.mediated.atTime ≤ s.contract.concluded.atTime)]

def SeparateChoice.transaction (s : SeparateChoice) (usesPayment : Bool) (c : Case) : Guard × Option Occurrence :=
  let (stored,assigned,source) :=
    if usesPayment then (s.separatePayment,s.paymentSeparatelyForThisService,paymentSource)
    else (s.separateCommitment,s.commitmentSeparatelyForThisService,separatelySource)
  let g := Guard.all [
    stored.checked "Bezeichneter Zahlungsvorgang oder Übernahme einer einzelnen Verpflichtung" [source] fun event => .all [
      .check "Eigenständiger Zahlungsvorgang dieser Position ist identifiziert" !event.name.isEmpty,
      event.observed c.trip.asOf "Zahlung oder Verpflichtung wurde für diese Reiseleistung festgestellt" [source],
      .check "Die Auswahl lag beim Abschluss des zugehörigen Zahlungsvorgangs bereits vor" (s.selected.atTime ≤ event.atTime)],
    fact source "Der gekennzeichnete Zahlungsvorgang ist ausschließlich der bezeichneten Leistung zugeordnet"
      assigned]
  (g,if g.established then stored.value? else none)

def separated (a b : SeparateChoice) (c : Case) (usesPayment : Bool) : Guard :=
  let source := if usesPayment then paymentSource else separatelySource
  let (first,actualFirst) := a.transaction usesPayment c
  let (next,actualNext) := b.transaction usesPayment c
  .all [first,next,match actualFirst,actualNext with
    | some x,some y =>
      if x.name == y.name then
        if x.atTime != y.atTime then fact source "Gleicher Zahlungsvorgang ist mit zwei Zeitpunkten belegt" .disputed
        else fact source "Beide Positionen verwenden einen einzigen Zahlungsvorgang" .no
      else .top
    | _,_ => gap source "Für beide Reiseleistungen sind eigenständige Zahlungsvorgänge zu belegen"]

structure SingleEncounter where
  contact : Encounter
  choices : List SeparateChoice
  exhaustiveChoices : Evidence := .unknown
  deriving Repr

def SingleEncounter.choiceEvidence (r : SingleEncounter) (c : Case) (usesPayment : Bool) (a : SeparateChoice) : Guard :=
  .all [a.bound r.contact c,(a.transaction usesPayment c).1]

def SingleEncounter.serviceFile (r : SingleEncounter) (c : Case) (usesPayment : Bool) : ServiceFile :=
  let checked := r.choices.map fun choice => (choice,r.choiceEvidence c usesPayment choice)
  let included := (checked.filter (·.2.established)).map (·.1.contract.performance)
  let openChoices := checked.filter (fun (_,support) => !support.established && !support.established false)
  let completeness := if openChoices.any (fun (_,support) => support.gaps.any (·.evidence == .disputed)) then .disputed
    else if !openChoices.isEmpty && r.exhaustiveChoices == .yes then .unknown
    else r.exhaustiveChoices
  ⟨included,completeness⟩

def SingleEncounter.choicePair (r : SingleEncounter) (c : Case) (usesPayment : Bool) (a b : SeparateChoice) : Guard :=
  .all [
    .check "Die Leistungen wurden mit eigenständig bezeichneten Vertrags- und Auswahlvorgängen vermittelt"
      (a.contract.id != b.contract.id && a.contract.performance.id != b.contract.performance.id && a.selected.name != b.selected.name),
    a.bound r.contact c,b.bound r.contact c,differentKinds a.contract b.contract c.trip,
    separated a b c usesPayment]

def SingleEncounter.qualifies (r : SingleEncounter) (c : Case) (usesPayment : Bool) : Guard :=
  let source := if usesPayment then paymentSource else separatelySource
  let localChoices := r.choices.filter (fun item => item.session == r.contact.identity)
  let eventHistory := r.contact.begins :: localChoices.flatMap (fun item =>
    [item.selected,item.mediated,item.contract.concluded] ++
      (if usesPayment then item.separatePayment else item.separateCommitment).value?.toList)
  .all [c.bound source,r.contact.bound c,
    evidenceTimeline eventHistory source,
    .deny (c.otherExceptions (r.serviceFile c usesPayment)),.deny c.dayTripExcluded,
    .any (r.choices.flatMap (fun a => r.choices.map (r.choicePair c usesPayment a)) ++ [
      fact source "Eine weitere einschlägige Paarung getrennter Verträge ist in der Zuordnungsakte belegt"
        (absentEvidence r.exhaustiveChoices)])]

private def sameContract (a b : ServiceContract) : Bool :=
  a.id == b.id && a.provider == b.provider && a.concluded.name == b.concluded.name &&
    a.concluded.atTime == b.concluded.atTime && a.performance.id == b.performance.id

def SingleEncounter.completedBy (r : SingleEncounter) (c : Case) (d : ServiceContract)
    (earlierPartnerAtSharedMarker earlierPairAtSharedMarker : Evidence) (source : String) : Guard :=
  let pairs := r.choices.flatMap fun a => (r.choices.filter (·.contract.id != a.contract.id)).map (a, ·)
  let matchesPath := fun test : SeparateChoice → SeparateChoice → Guard =>
    Guard.any ([true,false].map fun usesPayment => Guard.all [
      r.qualifies c usesPayment,
      .any (pairs.map fun (a,b) => Guard.all [r.choicePair c usesPayment a b,test a b])])
  let recordedNow := matchesPath fun a b =>
    if sameContract b.contract d then
      orderedAfter source "Der Abschluss des anderen einschlägigen Vertrags lag vorher"
        a.contract.concluded b.contract.concluded earlierPartnerAtSharedMarker
    else .bottom
  let previousPair := matchesPath fun a b =>
    let last := max a.contract.concluded.atTime b.contract.concluded.atTime
    if sameContract a.contract d || sameContract b.contract d || d.concluded.atTime < last then .bottom
    else if last == d.concluded.atTime then
      fact source "Ein anderes qualifiziertes Paar war bei derselben Zeitmarke schon vor dem geprüften Vertrag vollständig"
        earlierPairAtSharedMarker
    else .top
  .all [.any [recordedNow,
    fact source "Ein weiterer zu diesem Abschluss gehörender früherer Vertrag ist in der Kontaktakte belegt"
      (absentEvidence r.exhaustiveChoices)],.deny (.any [previousPair,
    fact source "Ein weiteres, schon vorher wirksames qualifiziertes Paar ist in der Kontaktakte belegt"
      (absentEvidence r.exhaustiveChoices)])]

inductive FirstContractRoute where
  | concludedByMediator (legallyContractedForOwnService : Evidence)
  | mediatedForAnotherTrader (mediationOfConcreteContract : Evidence)
  | unknown | disputed
  deriving Repr

structure TargetedOffer where
  first : ServiceContract
  firstWay : FirstContractRoute
  firstConfirmation : Occurrence
  confirmationReachedThisTravellerAndConcernsFirstContract : Evidence := .unknown
  second : ServiceContract
  intermediaryAction : Occurrence
  activelyInducedThisSpecificContract : Evidence := .unknown
  onlyIntroducedAnotherTrader : Evidence := .unknown
  actionAfterFirstContractAtSharedMarker : Evidence := .unknown
  secondAfterInducementAtSharedMarker : Evidence := .unknown
  assessmentOfEarlyFollowOn : ConfirmationReading := .openInterpretation
  deriving Repr

def TargetedOffer.firstBound (f : TargetedOffer) (c : Case) : Guard := .all [
  contractBound f.first c targetedSource,
  match f.firstWay with
  | .concludedByMediator assigned => .all [
    .check "Vermittler ist der im ersten Vertrag verpflichtete Anbieter" (f.first.provider == c.mediator),
    fact targetedSource "Erster Vertrag verpflichtet genau diesen Unternehmer zur Leistung" assigned]
  | .mediatedForAnotherTrader assigned => .all [
    .check "Erste vermittelte Leistung ist die Verpflichtung eines anderen Unternehmers" (f.first.provider != c.mediator),
    fact targetedSource "Erster wirksamer Vertrag wurde vom konkret bezeichneten Unternehmer vermittelt" assigned]
  | .unknown => gap targetedSource "Erster Vertrag mit oder vermittelt durch denselben Unternehmer"
  | .disputed => fact targetedSource "Rolle des Unternehmers beim ersten Vertrag ist streitig" .disputed]

def TargetedOffer.targeting (f : TargetedOffer) (c : Case) : Guard := .all [
  .check "Der gezielte Vermittlungsvorgang ist bezeichnet" !f.intermediaryAction.name.isEmpty,
  f.intermediaryAction.observed c.trip.asOf "Konkrete aktive Vermittlung der weiteren Leistung" [targetedSource],
  fact targetedSource "Das Verhalten des Unternehmers vermittelt diesen konkreten weiteren Vertrag in gezielter Weise"
    f.activelyInducedThisSpecificContract,
  .deny (fact introductionSource "Der Unternehmer hat den Reisenden lediglich mit dem anderen Unternehmer in Kontakt gebracht"
    f.onlyIntroducedAnotherTrader)]

def TargetedOffer.deadline (f : TargetedOffer) (c : Case) : Guard := .all [
  .check "Bestätigung des Abschlusses der ersten Reiseleistung ist bezeichnet" !f.firstConfirmation.name.isEmpty,
  f.firstConfirmation.observed c.trip.asOf "Die erste Vertragsbestätigung ist zum geprüften Zeitpunkt belegt" [targetedSource],
  fact targetedSource "Die Bestätigung betrifft den ersten bezeichneten Vertrag und hat den Reisenden erreicht"
    f.confirmationReachedThisTravellerAndConcernsFirstContract,
  .check "Bestätigung lag bei oder nach dem ersten Vertragsschluss" (f.first.concluded.atTime ≤ f.firstConfirmation.atTime),
  if f.firstConfirmation.atTime ≤ f.second.concluded.atTime then
    .check "Weiterer Vertrag ist spätestens 24 Stunden nach Bestätigung der ersten Leistung geschlossen"
      (f.second.concluded.atTime ≤ f.firstConfirmation.atTime + 24 * 60 * 60)
  else match f.assessmentOfEarlyFollowOn with
    | .openInterpretation => gap targetedSource "Rechtswirkung eines weiteren Abschlusses nach Erstvertrag und vor erster Bestätigung"
    | .requiresConfirmationBeforeFurtherContract =>
      .assumed "Künstliches Vergleichsprofil setzt die Bestätigung vor dem Folgeabschluss voraus" false [targetedSource]
    | .appliesOnlyAnUpperBoundFromConfirmation =>
      .assumed "Künstliches Vergleichsprofil setzt die Bestätigung nur als obere Zeitgrenze ein" true [targetedSource]]

def TargetedOffer.qualifies (f : TargetedOffer) (c : Case) : Guard := .all [
  c.bound targetedSource,f.firstBound c,contractBound f.second c targetedSource,
  .check "Herangezogener Folgevertrag ist eigener Vertrag mit einem anderen Unternehmer"
    (f.second.id != f.first.id && f.second.provider != c.mediator &&
      f.first.performance.id != f.second.performance.id && f.first.concluded.name != f.second.concluded.name),
  f.targeting c,differentKinds f.first f.second c.trip,
  evidenceTimeline [f.first.concluded,f.firstConfirmation,f.intermediaryAction,f.second.concluded] targetedSource,
  orderedAfter targetedSource "Gezielte Vermittlung folgt auf den ersten Vertrag"
    f.first.concluded f.intermediaryAction f.actionAfterFirstContractAtSharedMarker,
  orderedAfter targetedSource "Weiterer Abschluss folgt auf den konkreten Vermittlungsvorgang"
    f.intermediaryAction f.second.concluded f.secondAfterInducementAtSharedMarker,
  f.deadline c,.deny (c.otherExceptions ⟨[f.first.performance,f.second.performance],.yes⟩),.deny c.dayTripExcluded]

inductive Route where
  | singleContact (evidence : SingleEncounter)
  | targeted (evidence : TargetedOffer)
  deriving Repr

def Route.qualified (r : Route) (c : Case) : Guard :=
  match r with
  | .singleContact e => .any [e.qualifies c true,e.qualifies c false]
  | .targeted e => e.qualifies c

def Route.involves (r : Route) (c : Case) (contract : ServiceContract) : Guard :=
  let preserve := fun item : ServiceContract => .check "Der konkrete Folgevertrag ist Teil der belegten Vermittlung"
    (sameContract item contract)
  .all [r.qualified c,contractBound contract c scopeSource,
    match r with
    | .singleContact evidence =>
      let onPath := fun usesPayment => Guard.all [
        evidence.qualifies c usesPayment,
        .any (evidence.choices.map (fun choice => Guard.all [
          preserve choice.contract,evidence.choiceEvidence c usesPayment choice]) ++ [
          fact contactSource "Ein weiterer zugeordneter Vertrag im selben Qualifikationsweg ist in der Kontaktakte belegt"
            (absentEvidence evidence.exhaustiveChoices)])]
      .any [onPath true,onPath false]
    | .targeted evidence => .any [preserve evidence.first,preserve evidence.second]]

end GermanLegalLean.BGB.LinkedTravelServices
