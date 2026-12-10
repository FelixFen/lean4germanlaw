import GermanLegalLean.Statutes.BGB.LandPachtUseChanges
import GermanLegalLean.Statutes.BGB.PachtEnding

namespace GermanLegalLean.BGB.LandPachtAdjustment

open AvoidanceGrounds (Moment Observation)
open PachtContracts (fact gap relate sameMoment branch)
open LandPachtUseChanges (LandMatter MatterRef RelatedAct before)
open PachtEnding (PachtYear)

abbrev changeSource := "bgb.593.1.1.sustainable-gross-imbalance-adjustment-excluding-duration"
abbrev farmingSource := "bgb.593.1.2.no-rent-adjustment-for-tenants-management-absent-other-agreement"
abbrev waitingSource := "bgb.593.2.1.two-years-from-start-or-last-effective-change"
abbrev disasterSource := "bgb.593.2.2.exception-for-devastating-unusually-insured-events"
abbrev pachtYearSource := "bgb.593.3.1.effect-from-pacht-year-of-demand-at-earliest"
abbrev courtSource := "bgb.593.4.1.court-decision-after-other-party-refuses"
abbrev waiverSource := "bgb.593.5.1.nonwaivability-of-statutory-adjustment-right"
abbrev inducementSource := "bgb.593.5.2.invalid-special-incentive-or-penalty-tied-to-exercise"

inductive AdjustmentTarget where
  | duration | rent | anotherPerformance (identified : Evidence)
  | unknown | disputed
  deriving Repr

def AdjustmentTarget.adjustable : AdjustmentTarget → Guard
  | .duration => fact changeSource "Diese Änderung betrifft die Pachtdauer" .no
  | .rent => .top
  | .anotherPerformance scope => fact changeSource "Geänderte Vertragsleistung ist bezeichnet und betrifft nicht die Pachtdauer" scope
  | .unknown => gap changeSource "Rechtlich einschlägiger Gegenstand der konkret verlangten Änderung"
  | .disputed => fact changeSource "Gegenstand der Änderung ist streitig" .disputed

structure Circumstances where
  key : MatterRef
  materialChange : Observation
  setOriginalReciprocalPerformances : Evidence := .unknown
  sustainableChange : Evidence := .unknown
  generatesGrossImbalance : Evidence := .unknown
  rentReasonIsYieldChangeDueToTenantsManagement : Evidence := .unknown
  alternateAgreementForThisRentReason : Evidence := .unknown
  deriving Repr

def Circumstances.basis (c : Circumstances) (f : LandMatter) (demanded : Observation) : Guard :=
  if c.key != f.matter then gap changeSource "Veränderung und gegenseitige Verpflichtungen sind demselben Änderungsverlangen zugeordnet"
  else .all [f.scope changeSource,
    c.materialChange.seen f.lease.asOf "Die Änderung der Verhältnisse ist tatsächlich eingetreten" [changeSource],
    before f.lease.conclusion c.materialChange changeSource "Änderung der Verhältnisse trat nach Abschluss des Pachtvertrags ein",
    relate c.materialChange demanded Moment.noLaterThan changeSource "Die Änderung der Verhältnisse liegt dem Änderungsverlangen zeitlich zugrunde",
    fact changeSource "Die fraglichen Verhältnisse waren für die Festsetzung der Vertragsleistungen maßgebend" c.setOriginalReciprocalPerformances,
    fact changeSource "Die Änderung der bewerteten Verhältnisse ist nachhaltig" c.sustainableChange,
    fact changeSource "Diese Änderung hat bei den gegenseitigen Verpflichtungen ein grobes Missverhältnis verursacht" c.generatesGrossImbalance]

def Circumstances.managerException (c : Circumstances) (t : AdjustmentTarget) : Guard :=
  match t with
  | .rent => .all [fact farmingSource "Das geprüfte Pachtänderungsverlangen beruht auf einer Ertragsveränderung infolge der Bewirtschaftung durch den Pächter"
        c.rentReasonIsYieldChangeDueToTenantsManagement,
      .deny (fact farmingSource "Für gerade diesen Grund der Pachtänderung ist eine abweichende Vereinbarung festgestellt" c.alternateAgreementForThisRentReason)]
  | .duration | .anotherPerformance _ => .bottom
  | .unknown => gap farmingSource "Geprüfte Änderung betrifft die Pacht im Sinne dieser Ertragsregel"
  | .disputed => fact farmingSource "Geprüfte Änderung der Pacht als Anwendungsbereich dieser Ertragsregel ist streitig" .disputed

inductive Anchor where
  | initial (noLaterOperativePerformanceChangeThroughDemand : Evidence)
  | lastChange (samePacht : MatterRef) (operativeAt : Observation) (lastOperativeThroughDemand : Evidence)
  | unknown | disputed
  deriving Repr

structure WaitingPeriod where
  key : MatterRef
  anchor : Anchor
  firstEligibleAt : Option Moment := none
  legallyDeterminedTwoYearsFromAnchor : Evidence := .unknown
  deriving Repr

def WaitingPeriod.elapsed (p : WaitingPeriod) (f : LandMatter) (demanded : Observation) : Guard :=
  if p.key != f.matter then gap waitingSource "Zweijahreshorizont betrifft genau dieses Verlangen und Pachtverhältnis"
  else
    let (anchor,ok) := match p.anchor with
      | .initial verified => (f.lease.interval.begins,
          fact waitingSource "Seit Pachtbeginn ist bis zum Verlangen keine weitere wirksame Änderung der Vertragsleistungen eingetreten" verified)
      | .lastChange ref time confirmed => (time,
          if ref != f.matter then gap waitingSource "Zuordnung der letzten wirksamen Leistungsänderung zur geprüften Pacht"
          else .all [f.lease.interval.begins.seen f.lease.asOf "Beginn des Pachtverhältnisses liegt vor" [waitingSource],
            relate f.lease.interval.begins time Moment.noLaterThan waitingSource "Wirksame Leistungsänderung folgt auf den Pachtbeginn",
            fact waitingSource "Bezeichnete Änderung ist die letzte wirksame Änderung der Vertragsleistungen vor dem Verlangen" confirmed])
      | .unknown => (.unknown,gap waitingSource "Maßgeblicher Pachtbeginn oder letztes Wirksamwerden der Leistungsänderung")
      | .disputed => (.disputed,fact waitingSource "Anfangsereignis des Zweijahreszeitraums ist streitig" .disputed)
    .all [ok,anchor.seen f.lease.asOf "Das rechtlich maßgebliche Anfangsereignis ist belegt" [waitingSource],
      fact waitingSource "Zweijahresgrenze nach dem bezeichneten gesetzlichen Ereignis ist rechtlich bestimmt"
        p.legallyDeterminedTwoYearsFromAnchor,
      match p.firstEligibleAt with
      | some boundary => .all [before anchor (.occurred boundary) waitingSource "Die bezeichnete Grenze liegt nach ihrem Ausgangsereignis",
          relate (.occurred boundary) demanded Moment.noLaterThan waitingSource s!"Die Zweijahresgrenze {boundary.display} ist beim Verlangen erreicht"]
      | none => gap waitingSource "Rechtlich bestimmte erste Zeitmarke des möglichen Änderungsverlangens"]

structure NaturalEvent where
  key : MatterRef
  happened : Observation
  devastating : Evidence := .unknown
  insuranceCustomary : Evidence := .unknown
  fundamentallyAndLastinglyChangedThesePerformances : Evidence := .unknown
  deriving Repr

inductive DisasterFile where
  | established (event : NaturalEvent)
  | excludedAfterReview | unknown | disputed
  deriving Repr

def DisasterFile.bypassesWaiting (d : DisasterFile) (f : LandMatter) (c : Circumstances) : Guard :=
  match d with
  | .established e =>
    if e.key != f.matter then gap disasterSource "Naturereignis gehört zu genau den geprüften Vertragsleistungen"
    else .all [e.happened.seen f.lease.asOf "Das konkrete Naturereignis ist eingetreten" [disasterSource],
      relate e.happened c.materialChange Moment.noLaterThan disasterSource "Ereignis lag bei oder vor der konkreten Änderung der Verhältnisse",
      fact disasterSource "Das Naturereignis hat verwüstende Wirkung" e.devastating,
      .deny (fact disasterSource "Versicherungsschutz gegen dieses Ereignis ist üblich" e.insuranceCustomary),
      fact disasterSource "Durch das Naturereignis änderte sich das Verhältnis dieser Vertragsleistungen grundlegend und nachhaltig"
        e.fundamentallyAndLastinglyChangedThesePerformances]
  | .excludedAfterReview => .bottom
  | .unknown => gap disasterSource "Verwüstendes Naturereignis und üblicher Versicherungsschutz sind geprüft"
  | .disputed => fact disasterSource "Qualifizierendes Naturereignis ist streitig" .disputed

structure AdjustmentDemand where
  link : LandMatter
  request : RelatedAct
  target : AdjustmentTarget
  askedEffectFrom : Moment
  yearAtDemand : PachtYear
  circumstances : Circumstances
  waiting : WaitingPeriod
  naturalEvent : DisasterFile := .unknown
  deriving Repr

def AdjustmentDemand.otherParty (d : AdjustmentDemand) : String :=
  if d.request.actor == d.link.lease.ref.tenant then d.link.lease.ref.landlord else d.link.lease.ref.tenant

def AdjustmentDemand.made (d : AdjustmentDemand) : Guard :=
  let f := d.link
  .all [f.scope changeSource,
    .check "Änderung verlangt der Pächter oder Verpächter beim anderen Vertragsteil"
      (d.request.actor == f.lease.ref.tenant || d.request.actor == f.lease.ref.landlord),
    d.request.applies f d.request.actor d.otherParty changeSource "Konkretes rechtserhebliches Änderungsverlangen gegenüber dem anderen Teil",
    match d.request.event.when? with
    | some t => f.lease.interval.includes t changeSource
    | none => gap changeSource "Der Zeitpunkt des Verlangens fällt in die rechtliche Pachtzeit"]

def AdjustmentDemand.effectInRange (d : AdjustmentDemand) : Guard :=
  let f := d.link
  let year := d.yearAtDemand
  .all [year.applies f.lease pachtYearSource,
    (match d.request.event.when? with
     | some t => .check "Der gesetzlich zugeordnete Jahresabschnitt enthält den Zeitpunkt des Verlangens"
         ((compare year.yearStart t.day).isLE && (compare t.day year.firstDateAfterYear).isLT)
     | none => gap pachtYearSource "Pachtjahr der Erklärung des Änderungsverlangens"),
    .check "Beantragte Wirkung setzt im Pachtjahr des Verlangens oder später ein"
      ((compare year.yearStart d.askedEffectFrom.day).isLE)]

def AdjustmentDemand.hasGround (d : AdjustmentDemand) : Guard := .all [d.made,d.target.adjustable,
  d.circumstances.basis d.link d.request.event,
  .deny (d.circumstances.managerException d.target),
  .any [d.waiting.elapsed d.link d.request.event,d.naturalEvent.bypassesWaiting d.link d.circumstances]]

def AdjustmentDemand.permittedInRequestedScope (d : AdjustmentDemand) : Guard := .all [d.hasGround,d.effectInRange]

structure CourtApplication where
  refusal : RelatedAct
  application : RelatedAct
  court : String
  deriving Repr

def CourtApplication.permitted (a : CourtApplication) (d : AdjustmentDemand) : Guard := .all [
  d.permittedInRequestedScope,.check "Landwirtschaftsgericht ist bezeichnet" !a.court.isEmpty,
  a.refusal.applies d.link d.otherParty d.request.actor courtSource "Andere Vertragspartei verweigert Zustimmung zur konkret verlangten Änderung",
  relate d.request.event a.refusal.event Moment.noLaterThan courtSource "Verweigerung betrifft das bereits erklärte Änderungsverlangen",
  a.application.applies d.link d.request.actor a.court courtSource "Antrag derselben Vertragspartei beim Landwirtschaftsgericht",
  relate a.refusal.event a.application.event Moment.noLaterThan courtSource "Antrag liegt seit der einschlägigen Verweigerung vor"]

inductive ClauseEffect where
  | relinquishRight
  | specialDisadvantageIfExercised | specialDisadvantageIfNotExercised
  | specialAdvantageIfExercised | specialAdvantageIfNotExercised
  | unrelated | unknown | disputed
  deriving Repr

structure AdjustmentClause where
  link : LandMatter
  agreement : Observation
  targetIsStatutoryRightUnder593OneToFour : Evidence := .unknown
  effect : ClauseEffect
  deriving Repr

def AdjustmentClause.invalidFor (a : AdjustmentClause) (waiver : Bool) : Guard :=
  let src := if waiver then waiverSource else inducementSource
  .all [a.link.scope src,a.agreement.seen a.link.lease.asOf "Betroffene Vereinbarung wurde geschlossen" [src],
    fact src "Beschränkte oder besonders bewertete Ausübung betrifft den gesetzlichen Anspruch aus § 593 Absätze 1 bis 4"
      a.targetIsStatutoryRightUnder593OneToFour,
    match a.effect with
    | .relinquishRight => .check "Klausel enthält einen Verzicht auf das gesetzliche Recht" waiver
    | .specialDisadvantageIfExercised | .specialDisadvantageIfNotExercised |
      .specialAdvantageIfExercised | .specialAdvantageIfNotExercised =>
        .check "Klausel bindet einen besonderen Vor- oder Nachteil an Ausübung oder Nichtausübung" (!waiver)
    | .unrelated => .bottom
    | .unknown => gap src "Bedeutung und Verknüpfung der Vertragsklausel"
    | .disputed => fact src "Bedeutung oder Anknüpfung der Vertragsklausel ist streitig" .disputed]

def demandFindings (d : AdjustmentDemand) (a : CourtApplication) : List (Branch String) :=
  let r := d.link.lease
  let emit := fun id text sources g => branch "land-adjustment" id text r sources g
  [emit "duration-excluded" "Die gesetzliche Anpassung erstreckt sich nicht auf die Pachtdauer."
    [changeSource] (.all [d.made,match d.target with
      | .duration => .top
      | .unknown => gap changeSource "Geprüfte Änderung ist der Pachtdauer zugeordnet"
      | .disputed => fact changeSource "Die Zuordnung der Änderung zur Pachtdauer ist streitig" .disputed
      | _ => .bottom]),
   emit "tenant-management-exception" "Der geprüfte Ertragsgrund aus der Bewirtschaftung des Pächters trägt mangels abweichender Vereinbarung keine Änderung der Pacht."
    [farmingSource] (.all [d.made,d.circumstances.basis d.link d.request.event,d.circumstances.managerException d.target]),
   emit "two-years-elapsed" "Die beiden gesetzlich maßgeblichen Jahre seit Beginn oder letzter wirksamer Änderung sind beim Verlangen erreicht."
    [waitingSource] (.all [d.made,d.waiting.elapsed d.link d.request.event]),
   emit "disaster-exception" "Das verwüstende Naturereignis mit unüblichem Versicherungsschutz eröffnet die Ausnahme von der Zweijahresgrenze."
    [disasterSource] (.all [d.made,d.naturalEvent.bypassesWaiting d.link d.circumstances]),
   emit "effective-year" "Beantragter Wirkungsbeginn fällt frühestens in das Pachtjahr der Erklärung."
    [pachtYearSource] (.all [d.made,d.effectInRange]),
   emit "adjustment-claim" "Die bezeichnete Partei kann im geprüften Umfang Änderung des Landpachtvertrags verlangen."
    [changeSource,farmingSource,waitingSource,disasterSource,pachtYearSource] d.permittedInRequestedScope,
   emit "apply-to-court" "Die Partei kann wegen der Verweigerung die Entscheidung des Landwirtschaftsgerichts beantragen."
    [courtSource] (a.permitted d)]

def clauseFindings (a : AdjustmentClause) : List (Branch String) :=
  let r := a.link.lease
  [branch "land-adjustment" "waiver" "Der innerhalb der gesetzlichen Anpassungsrechte erklärte Verzicht ist unwirksam."
    r [waiverSource] (a.invalidFor true),
   branch "land-adjustment" "inducement" "Die Vereinbarung des besonderen Vorteils oder Nachteils für Ausübung oder Nichtausübung ist unwirksam."
    r [inducementSource] (a.invalidFor false)]

namespace Examples
open PachtContracts.Examples (day parcel review)
open LandPachtUseChanges.Examples (link openBy)
open PachtEnding.Examples (civil)

private def longLease := {review with conclusion := .occurred (civil 2023 12 3),interval :=
  {review.interval with begins := .occurred (civil 2024 1 1)}}
private def dispute : LandMatter := link "Preisänderung nach Ertragsverlagerung" longLease
private def asked : RelatedAct := ⟨dispute.matter,parcel.tenant,parcel.landlord,.occurred (day 14),.yes⟩
private def year : PachtYear := ⟨parcel,review.asOf,(civil 2026 1 1).day,(civil 2026 7 1).day,(civil 2027 1 1).day,.yes⟩
private def facts : Circumstances := ⟨dispute.matter,.occurred (day 9),.yes,.yes,.yes,.no,.no⟩
private def alternate := {facts with rentReasonIsYieldChangeDueToTenantsManagement := .yes, alternateAgreementForThisRentReason := .yes}
private def twoYears : WaitingPeriod := ⟨dispute.matter,.initial .yes,some (civil 2026 1 1),.yes⟩
private def tooSoon : WaitingPeriod := ⟨dispute.matter,.lastChange dispute.matter (.occurred (day 4)) .yes,some (civil 2028 12 4),.yes⟩
private def demand : AdjustmentDemand := ⟨dispute,asked,.rent,civil 2026 1 1,year,facts,twoYears,.excludedAfterReview⟩
private def natural : NaturalEvent := ⟨dispute.matter,.occurred (day 8),.yes,.no,.yes⟩
private def refuse : RelatedAct := ⟨dispute.matter,parcel.landlord,parcel.tenant,.occurred (day 15),.yes⟩
private def toCourt : CourtApplication := ⟨refuse,⟨dispute.matter,parcel.tenant,"Landwirtschaftsgericht West",.occurred (day 17),.yes⟩,
  "Landwirtschaftsgericht West"⟩
private def clause : AdjustmentClause := ⟨dispute,.occurred (civil 2023 12 3),.yes,.relinquishRight⟩

set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

theorem adjustmentRequiresGrossSustainableChangeMinusStatutoryExceptions :
    demand.permittedInRequestedScope.established = true ∧
    {demand with target := .duration}.permittedInRequestedScope.established false = true ∧
    {demand with circumstances := {facts with sustainableChange := .no}}.permittedInRequestedScope.established false = true ∧
    {demand with circumstances := {facts with rentReasonIsYieldChangeDueToTenantsManagement := .yes}}.permittedInRequestedScope.established false = true ∧
    {demand with circumstances := alternate}.permittedInRequestedScope.established = true ∧
    openBy {demand with circumstances := {facts with generatesGrossImbalance := .unknown}}.permittedInRequestedScope = true := by decide

theorem lastModificationAndDisasterChangeTheWaitingRuleOnlyInScope :
    {demand with waiting := tooSoon}.permittedInRequestedScope.established false = true ∧
    {demand with waiting := tooSoon,naturalEvent := .established natural}.permittedInRequestedScope.established = true ∧
    {demand with waiting := tooSoon,naturalEvent := .established {natural with insuranceCustomary := .yes}}.permittedInRequestedScope.established false = true ∧
    openBy {demand with waiting := tooSoon,naturalEvent := .established {natural with insuranceCustomary := .unknown}}.permittedInRequestedScope = true := by decide

theorem requestedPachtYearAndRefusalConstrainThePossibleCourtRoute :
    demand.effectInRange.established = true ∧
    {demand with askedEffectFrom := civil 2025 12 31}.effectInRange.established false = true ∧
    (toCourt.permitted demand).established = true ∧
    ({toCourt with refusal := {refuse with event := .absent}}.permitted demand).established false = true ∧
    openBy ({toCourt with refusal := {refuse with key := (link "Fremde Anpassung").matter}}.permitted demand) = true := by decide

theorem waiverAndSpecialTermsTrackTheActualStatutoryRight :
    (clause.invalidFor true).established = true ∧
    ({clause with effect := .specialDisadvantageIfExercised}.invalidFor false).established = true ∧
    ({clause with effect := .specialAdvantageIfNotExercised}.invalidFor false).established = true ∧
    ({clause with targetIsStatutoryRightUnder593OneToFour := .no}.invalidFor true).established false = true ∧
    openBy ({clause with targetIsStatutoryRightUnder593OneToFour := .unknown}.invalidFor true) = true := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"LPA-" ++ id,description,findings,review.asOf.tick?,[],
    ["Ertragsursache, grobes Missverhältnis, Pachtjahr und Zweijahresgrenze sind fallbezogene Beurteilungen."]⟩

def cases : List PackageCase := [
  demo "AENDERUNGSVERLANGEN" "Belegte nachhaltige Verschiebung der für die Pacht maßgeblichen Bedingungen und rechtlich einschlägiges Pachtjahr."
    (demandFindings demand toCourt),
  demo "PACHTDAUER-AUSGENOMMEN" "Das begründete Verlangen betrifft die Dauer des Vertrags." (demandFindings {demand with target := .duration} toCourt),
  demo "EIGENE-BEWIRTSCHAFTUNG" "Ertragsänderung aufgrund der konkreten Bewirtschaftung des Pächters. Eine abweichende Vereinbarung fehlt belegt."
    (demandFindings {demand with circumstances := {facts with rentReasonIsYieldChangeDueToTenantsManagement := .yes}} toCourt),
  demo "ABWEICHENDE-VEREINBARUNG" "Die Parteien haben für genau den Ertragsgrund eine anderweitige einschlägige Vereinbarung getroffen."
    (demandFindings {demand with circumstances := alternate} toCourt),
  demo "LETZTE-AENDERUNG-WENIGER-ALS-ZWEI-JAHRE" "Seit der letzten wirksamen Leistungsänderung sind noch keine zwei Jahre vergangen."
    (demandFindings {demand with waiting := tooSoon} toCourt),
  demo "UNUEBLICH-VERSICHERTER-NATURSCHADEN" "Verwüstendes Naturereignis ohne üblichen Versicherungsschutz verändert die Leistungen grundlegend und nachhaltig."
    (demandFindings {demand with waiting := tooSoon,naturalEvent := .established natural} toCourt),
  demo "VERSICHERUNG-OFFEN" "Ein Naturereignis ist belegt. Ob Versicherungsschutz gegen das Ereignis üblich ist, bleibt offen."
    (demandFindings {demand with waiting := tooSoon,naturalEvent := .established {natural with insuranceCustomary := .unknown}} toCourt),
  demo "WIRKUNG-VOR-PACHTJAHR" "Die Partei fordert Änderung für die Zeit vor dem Pachtjahr der Erklärung."
    (demandFindings {demand with askedEffectFrom := civil 2025 12 31} toCourt),
  demo "KEINE-WEIGERUNG" "Ein einschlägiges Änderungsverlangen wurde erklärt. Eine Weigerung der Gegenseite ist ausgeschlossen."
    (demandFindings demand {toCourt with refusal := {refuse with event := .absent}}),
  demo "RECHTSVERZICHT" "Die Klausel versucht einen Verzicht auf gerade die Rechte des § 593 Absätze 1 bis 4."
    (clauseFindings clause),
  demo "SONDERVORTEIL-FUER-NICHTAUSUEBUNG" "Die Vereinbarung belohnt den Verzicht auf die Ausübung mit einem besonderen Vorteil."
    (clauseFindings {clause with effect := .specialAdvantageIfNotExercised}),
  demo "KLAUSEL-GEGENSTAND-OFFEN" "Ob die Klausel die gesetzlich geschützte Befugnis erfasst, ist noch ungeklärt."
    (clauseFindings {clause with targetIsStatutoryRightUnder593OneToFour := .unknown})]

end Examples

def package : Package := ⟨"land-pacht-adjustment","Änderung von Landpachtverträgen nach § 593 BGB",Examples.cases⟩

end GermanLegalLean.BGB.LandPachtAdjustment
