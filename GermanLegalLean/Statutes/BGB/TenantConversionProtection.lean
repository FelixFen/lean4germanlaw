import GermanLegalLean.Statutes.BGB.LeaseObligationsAndRentReduction
import GermanLegalLean.Statutes.BGB.RentCapAndDesignation

namespace GermanLegalLean.BGB.TenantConversionProtection

open LeaseObligationsAndRentReduction (LeaseContext LeaseRef Handover)
open RentCapAndDesignation (Area Land)
open PerformanceBreach (Record)
open AvoidanceGrounds (Moment Observation)

abbrev baseSource := "bgb.577a.1.1.bar-after-conversion-and-sale"
abbrev collectiveSource := "bgb.577a.1a.1.corresponding-protection"
abbrev coSaleSource := "bgb.577a.1a.1.1.sale-to-partnership-or-several-acquirers"
abbrev coBurdenSource := "bgb.577a.1a.1.2.use-displacing-encumbrance"
abbrev familySource := "bgb.577a.1a.2.family-or-household-exception"
abbrev priorSource := "bgb.577a.1a.2.prior-condominium-exception"
abbrev extensionSource := "bgb.577a.2.1.local-extension-of-waiting-period"
abbrev delegationSource := "bgb.577a.2.2.designation-and-ten-year-regulatory-duration"
abbrev earlierStartSource := "bgb.577a.2a.1.earlier-start-after-collective-transaction"
abbrev clauseSource := "bgb.577a.3.1.tenant-disadvantaging-clause-ineffective"

private def fact (src label : String) (value : Evidence) : Guard := .fact label value [src]
private def unresolved (src label : String) : Guard := fact src label .unknown
private def atTick (m : Moment) (src : String) (k : Tick → Guard) : Guard :=
  match m.tick? with
  | some t => k t
  | none => unresolved src "Bezugstag lässt sich dieser Zeitachse nicht zuordnen"

private def strictlyAfter (a b : Observation) (src label : String) : Guard :=
  match a, b with
  | .occurred target, .occurred start =>
    if target.noLaterThan start && start.noLaterThan target then unresolved src (label ++ " · Reihenfolge bei gleicher Zeitmarke")
    else .check label (start.noLaterThan target)
  | .disputed, _ | _, .disputed => fact src label .disputed
  | .absent, _ | _, .absent => .bottom
  | _, _ => unresolved src label

inductive TenantKind where
  | publicLegalPerson | recognizedPrivateWelfareProvider | other | unresolved | disputed
  deriving Repr

structure AccommodationScope where
  lease : LeaseRef
  tenantKind : TenantKind
  concludedToHousePeopleWithUrgentHousingNeed : Evidence := .unknown
  qualifyingLegalStatusAtFormation : Evidence := .unknown
  deriving Repr

def AccommodationScope.correspondingApplication (e : AccommodationScope) (lease : LeaseContext) (src : String) : Guard :=
  .all [.check "Überlassungszweck und Trägerstatus betreffen genau dieses Mietverhältnis" (e.lease == lease.key),
    (match lease.kind with
     | .residential | .nonResidentialRooms => fact src "Bestimmte Räume sind Gegenstand des Vertrags" lease.identifiedKind
     | .otherProperty => .bottom
     | .unresolved => unresolved src "Räume als Mietgegenstand des Trägervertrags"
     | .disputed => fact src "Räume als Mietgegenstand des Trägervertrags" .disputed),
    (match e.tenantKind with
     | .publicLegalPerson | .recognizedPrivateWelfareProvider =>
       fact src "Der Mieter gehört beim relevanten Vertragsschluss zu einer der bezeichneten Trägergruppen (§ 578 Abs. 3 Satz 1)"
         e.qualifyingLegalStatusAtFormation
     | .other => .bottom
     | .unresolved => unresolved src "Rechtliche Art des Trägers"
     | .disputed => fact src "Rechtliche Art des Trägers" .disputed),
    fact src "Der Vertrag dient der Wohnraumüberlassung an Menschen mit dringendem Wohnungsbedarf"
      e.concludedToHousePeopleWithUrgentHousingNeed]

structure Premises where
  lease : LeaseContext
  area : Area
  handover : Handover
  handedOverAt : Observation
  institutionalLease : Record AccommodationScope := {}
  deriving Repr

def Premises.housingScope (p : Premises) (src : String) : Guard :=
  .any [p.lease.residential src,
    p.institutionalLease.guard "Entsprechende Anwendung im überprüften Trägermietverhältnis" [src]
      (·.correspondingApplication p.lease src)]

def Premises.scope (p : Premises) (asOf : Moment) (src : String) : Guard := atTick asOf src fun asOfTick =>
  .all [p.lease.during asOfTick src, p.housingScope src,
    p.handover.qualified p.lease asOfTick src,
    p.handedOverAt.seen asOf "Überlassungszeitpunkt des konkreten Mietverhältnisses belegt" [src],
    (match p.handedOverAt.when? with
     | some handover => .check "Überlassungsereignis und Kalenderzeit sind genau demselben Ereignis zugeordnet"
         (handover.tick? == some p.handover.event.atTime)
     | none => unresolved src "Überlassungsdatum für den Fristweg")]

structure Condominium where
  lease : LeaseRef
  unit : String
  completed : Observation
  ownershipConstitutedForThisDwelling : Evidence := .unknown
  deriving Repr

def Condominium.established (c : Condominium) (p : Premises) (asOf : Moment) (src : String) : Guard :=
  .all [.check "Begründetes Wohnungseigentum erfasst genau die konkret vermieteten Räume"
      (c.lease == p.lease.key && !c.unit.isEmpty),
    c.completed.seen asOf "Begründung des Wohnungseigentums ist zeitlich belegt" [src],
    fact src "Wohnungseigentum ist für diese Wohnung rechtlich begründet" c.ownershipConstitutedForThisDwelling]

structure CondominiumSale where
  condominium : Condominium
  lease : LeaseRef
  unit : String
  buyer : String
  completed : Observation
  legalDisposalOfIdentifiedCondominium : Evidence := .unknown
  deriving Repr

def CondominiumSale.established (c : CondominiumSale) (p : Premises) (asOf : Moment) : Guard :=
  .all [p.scope asOf baseSource, c.condominium.established p asOf baseSource,
    .check "Veräußerung betrifft dieselben Räume und dasselbe begründete Wohnungseigentum"
      (c.lease == p.lease.key && c.unit == c.condominium.unit && !c.buyer.isEmpty),
    c.completed.seen asOf "Rechtlich maßgebliche Veräußerung des bestimmten Wohnungseigentums ist belegt" [baseSource],
    fact baseSource "Die bezeichnete Veräußerung dieses Wohnungseigentums ist rechtlich vollzogen"
      c.legalDisposalOfIdentifiedCondominium,
    strictlyAfter c.condominium.completed p.handedOverAt baseSource "Wohnungseigentum wurde nach Überlassung an diesen Mieter begründet",
    strictlyAfter c.completed c.condominium.completed baseSource "Die Veräußerung liegt nach Begründung des bezeichneten Wohnungseigentums"]

inductive Holders where
  | partnership (identity : String) (factOfLegalKind : Evidence)
  | multiplePeople (identities : List String) (completeAndFactOfLegalKind : Evidence)
  | singleAcquirer | unknown | disputed
  deriving Repr

def Holders.established (holders : Holders) (src : String) : Guard :=
  match holders with
  | .partnership who determined => .all [.check "Personengesellschaft ist bezeichnet" !who.isEmpty,
      fact src "Der genau bezeichnete Rechtsträger ist eine Personengesellschaft" determined]
  | .multiplePeople who determined => .all [.check "Mindestens zwei verschiedene Erwerber sind konkret bezeichnet"
        (who.all (!·.isEmpty) && who.eraseDups.length ≥ 2),
      fact src "Die bezeugte Mehrzahl erfasst die tatsächlich maßgeblichen Erwerber" determined]
  | .singleAcquirer => .bottom
  | .unknown => unresolved src "Rechtliche Einordnung der Erwerberseite"
  | .disputed => fact src "Rechtliche Einordnung der Erwerberseite" .disputed

inductive CollectiveActKind where
  | sale (effectiveDisposal : Evidence)
  | encumbrance (right : String) (effectiveEncumbrance : Evidence) (exerciseWouldDepriveContractualUse : Evidence)
  deriving Repr

def CollectiveActKind.source : CollectiveActKind → String
  | .sale _ => coSaleSource
  | .encumbrance .. => coBurdenSource

def CollectiveActKind.established : (k : CollectiveActKind) → Guard
  | .sale disposal => fact coSaleSource "Vermieteter Wohnraum ist an die bezeichneten Personen rechtlich veräußert" disposal
  | .encumbrance right charge loss => .all [
      .check "Konkret belastendes Recht ist bezeichnet" !right.isEmpty,
      fact coBurdenSource "Vermieteter Wohnraum ist zugunsten dieser Personen wirksam belastet" charge,
      fact coBurdenSource "Die Ausübung dieses Rechts entzieht dem Mieter den vertragsgemäßen Gebrauch" loss]

structure CollectiveAct where
  lease : LeaseRef
  holders : Holders
  kind : CollectiveActKind
  completed : Observation
  everyoneBelongsToSameFamily : Evidence := .unknown
  everyoneBelongsToSameHousehold : Evidence := .unknown
  earlierCondominium : Record Condominium := {}
  deriving Repr

def CollectiveAct.meetsPrimaryConditions (a : CollectiveAct) (p : Premises) (asOf : Moment) : Guard :=
  let src := a.kind.source
  .all [p.scope asOf src, .check "Vorgang betrifft genau die konkret vermieteten Räume" (a.lease == p.lease.key),
    a.holders.established src, a.kind.established,
    a.completed.seen asOf "Maßgeblicher Vollzug des bezeichneten Vorgangs ist belegt" [src],
    strictlyAfter a.completed p.handedOverAt src "Der bezeichnete Vorgang wurde nach Überlassung an diesen Mieter vollzogen"]

def CollectiveAct.familyOrHousehold (a : CollectiveAct) : Guard := .any [
  fact familySource "Gesellschafter oder Erwerber gehören alle derselben Familie an" a.everyoneBelongsToSameFamily,
  fact familySource "Gesellschafter oder Erwerber gehören alle demselben Haushalt an" a.everyoneBelongsToSameHousehold]

def CollectiveAct.establishedEarlierCondominium (a : CollectiveAct) (p : Premises) (asOf : Moment) : Guard :=
  a.earlierCondominium.guard "Begründetes Wohnungseigentum vor der Überlassung" [priorSource] (fun c =>
    if c.lease != p.lease.key then unresolved priorSource "Früheres Wohnungseigentum für genau die vermieteten Räume"
    else .all [c.established p asOf priorSource,
      strictlyAfter p.handedOverAt c.completed priorSource "Wohnungseigentum wurde vor der Überlassung begründet"])

def CollectiveAct.qualified (a : CollectiveAct) (p : Premises) (asOf : Moment) : Guard :=
  .all [a.meetsPrimaryConditions p asOf, .deny a.familyOrHousehold, .deny (a.establishedEarlierCondominium p asOf)]

structure Retiming where
  early : CollectiveAct
  conversion : Condominium
  legallySameChain : Evidence := .unknown
  deriving Repr

def Retiming.qualified (r : Retiming) (p : Premises) (asOf : Moment) : Guard :=
  .all [r.early.qualified p asOf, r.conversion.established p asOf earlierStartSource,
    strictlyAfter r.conversion.completed r.early.completed earlierStartSource
      "Begründung des Wohnungseigentums folgt auf die bezeichnete Veräußerung oder Belastung nach Absatz 1a",
    fact earlierStartSource "Die Rechtsfolge betrifft denselben, durch den früheren Vorgang geschützten Vermietungszusammenhang"
      r.legallySameChain]

inductive WaitingBasis where
  | ordinary (sale : CondominiumSale) (priorCollectiveBasisExcluded : Evidence)
  | collective (transaction : CollectiveAct)
  | earlierStart (retiming : Retiming)
  deriving Repr

def WaitingBasis.scope (b : WaitingBasis) (p : Premises) (atTime : Moment) : Guard :=
  match b with
  | .ordinary sale excluded => .all [sale.established p atTime,
      fact earlierStartSource "Kein nach Absatz 2a für diese Kündigung vorrangiger früherer Vorgang ist einschlägig" excluded]
  | .collective act => act.qualified p atTime
  | .earlierStart linked => linked.qualified p atTime

def WaitingBasis.start : WaitingBasis → Observation
  | .ordinary sale _ => sale.completed
  | .collective act => act.completed
  | .earlierStart linked => linked.early.completed

structure LocalOrdinance where
  version : String
  area : Area
  issuedBy : Land
  promulgation : Observation
  firstInForce : Deadlines.Date
  lastInForce : Deadlines.Date
  prescribedMonths : Nat
  validActOfCompetentStateGovernment : Evidence := .unknown
  pronouncedSpecialHousingShortage : Evidence := .unknown
  supportsOnlyDesignationAndWaitingTerm : Evidence := .unknown
  namesEnablingProvision : Evidence := .unknown
  otherLegalRequirementsEstablished : Evidence := .unknown
  deriving Repr

def LocalOrdinance.validDuration (o : LocalOrdinance) : Guard :=
  match Deadlines.periodEnd o.firstInForce .dayStart (.years 10) with
  | .ok term => .check "Verordnung endet für dieses Gebiet binnen zehn Jahren ab ihrem Inkrafttreten"
      ((compare o.firstInForce o.lastInForce).isLE && (compare o.lastInForce term.lastDay).isLE)
  | .error _ => unresolved delegationSource "Kalendergrenze der Verordnungsgeltung"

def LocalOrdinance.validWaitingPeriod (o : LocalOrdinance) : Guard := .all [
  .check "Die bestimmte Schutzfrist des Mieters überschreitet zehn Jahre nicht" (o.prescribedMonths ≤ 120),
  if o.prescribedMonths ≥ 36 then .top
  else unresolved extensionSource "Rechtliche Beurteilung einer Frist unterhalb der gesetzlichen Dreijahresfrist"]

def LocalOrdinance.covered (o : LocalOrdinance) (asOf : Moment) : Guard := .all [
  .check "Verordnungsfassung und Gebiet sind benannt und demselben Land zugeordnet"
    (!o.version.isEmpty && o.area.identified && o.area.land == o.issuedBy),
  o.promulgation.seen asOf "Verkündung der konkret geprüften Verordnung ist belegt" [delegationSource],
  fact delegationSource "Zuständige Landesregierung hat die konkret bezeichnete Rechtsverordnung erlassen"
    o.validActOfCompetentStateGovernment,
  fact extensionSource "Ausreichende Versorgung mit Mietwohnungen zu angemessenen Bedingungen ist im Gebiet besonders gefährdet"
    o.pronouncedSpecialHousingShortage,
  fact delegationSource "Dieser Verordnungszweig bestimmt Gebiet und Frist nach § 577a Abs. 2"
    o.supportsOnlyDesignationAndWaitingTerm,
  fact delegationSource "Die Rechtsverordnung gibt ihre maßgebliche Rechtsgrundlage an (Art. 80 Abs. 1 Satz 3 GG)"
    o.namesEnablingProvision,
  o.validWaitingPeriod, o.validDuration,
  fact delegationSource "Weitere formelle und materielle Anwendungsvoraussetzungen sind für diese Verordnungsfassung belegt"
    o.otherLegalRequirementsEstablished]

structure LocalApplication where
  ordinance : LocalOrdinance
  reference : LeaseRef
  legallyDecisiveDay : Deadlines.Date
  attachesToThisTenancyAndHistory : Evidence := .unknown
  dwellingFallsWithinTheDesignatedArea : Evidence := .unknown
  deriving Repr

def LocalApplication.applies (a : LocalApplication) (p : Premises) (asOf : Moment) : Guard := .all [
  a.ordinance.covered asOf,
  .check "Anwendung betrifft denselben Mietvertrag und die dort bezeichnete räumliche Zuordnung"
    (a.reference == p.lease.key && p.area.land == a.ordinance.area.land &&
      p.area.municipality == a.ordinance.area.municipality),
  .check "Rechtlich maßgeblicher Tag liegt im Geltungszeitraum der konkret bestimmten Landesverordnung"
    ((compare a.ordinance.firstInForce a.legallyDecisiveDay).isLE &&
      (compare a.legallyDecisiveDay a.ordinance.lastInForce).isLE && (compare a.legallyDecisiveDay asOf.day).isLE),
  fact extensionSource "Der für diese Kündigungsprüfung rechtlich maßgebliche Anwendungszeitpunkt der Verordnung wurde bestimmt"
    a.attachesToThisTenancyAndHistory,
  fact extensionSource "Gerade die bezeichneten Mieträume liegen nach der konkreten Grenzziehung im Gebiet"
    a.dwellingFallsWithinTheDesignatedArea]

inductive TerminationGround where
  | need | economicUse | other | unknown | disputed
  deriving Repr

def TerminationGround.covered (g : TerminationGround) : Guard :=
  match g with
  | .need | .economicUse => .top
  | .other => .bottom
  | .unknown => unresolved baseSource "Kündigungsgrund ist dem § 573 Abs. 2 Nr. 2 oder 3 zuzuordnen"
  | .disputed => fact baseSource "Einordnung des konkreten Kündigungsgrundes ist streitig" .disputed

structure Review where
  premises : Premises
  relyingParty : String
  reference : Moment
  kind : TerminationGround
  legalRelationToTheConveyance : Evidence
  history : WaitingBasis
  localRegime : Record LocalApplication := {}
  chronologicalInputsLegallyEstablished : Evidence := .unknown
  deriving Repr

def Review.scope (r : Review) : Guard := .all [r.history.scope r.premises r.reference, r.kind.covered,
  .check "Erwerber, Belastungsbegünstigter oder Rechtsnachfolger als Berufender bezeichnet" !r.relyingParty.isEmpty,
  fact baseSource "Berufender ist der durch den konkret geprüften Sachverhalt erfasste Erwerber oder begünstigte Rechtsnachfolger"
    r.legalRelationToTheConveyance,
  fact baseSource "Der für die Vorschrift maßgebliche Fristbeginn und der rechtliche Auswertungszeitpunkt sind bestimmt"
    r.chronologicalInputsLegallyEstablished]

def lastDay (b : WaitingBasis) (months : Nat) : Option Deadlines.Date := do
  let start ← b.start.when?
  let calculated ← (Deadlines.periodEnd start.day .event (.months months)).toOption
  return calculated.lastDay

def Review.within (r : Review) (months : Nat) (src : String) : Guard :=
  match lastDay r.history months with
  | some endDay => .check s!"§§ 187–188: Frist läuft längstens bis Ablauf des {Deadlines.dateText endDay}"
      (compare r.reference.day endDay).isLE
  | none => unresolved src "Rechtlich zugeordnete kalendarische Fristgrenze"

def Review.statutoryBar (r : Review) : Guard := .all [r.scope, r.within 36 baseSource]

def Review.regionalBar (r : Review) : Guard := .all [r.scope, r.within 120 extensionSource,
  r.localRegime.guard "Anwendbarer und von der Ermächtigung gedeckter Verlängerungszweig" [extensionSource] (fun a =>
    .all [a.applies r.premises r.reference, r.within a.ordinance.prescribedMonths extensionSource])]

def Review.bar (r : Review) : Guard := .any [r.statutoryBar, r.regionalBar]

def Review.elapsed (r : Review) : Guard := .all [r.scope, .deny r.statutoryBar, .deny r.regionalBar]

structure LeaseClause where
  lease : LeaseRef
  id : String
  agreed : Observation
  legallyWorsensSpecificProtection : Evidence := .unknown
  deriving Repr

def LeaseClause.invalid (c : LeaseClause) (r : Review) : Guard := atTick r.reference clauseSource fun asOf =>
  .all [r.premises.lease.contract asOf clauseSource, r.premises.housingScope clauseSource,
    .check "Vereinbarung weicht für genau das bezeichnete Mietverhältnis ab" (c.lease == r.premises.lease.key && !c.id.isEmpty),
    c.agreed.seen r.reference "Konkrete abweichende Vereinbarung zu dieser Kündigungsbeschränkung" [clauseSource],
    fact clauseSource "Der Inhalt der Abrede verringert nach eigenständiger rechtlicher Beurteilung den zwingenden Schutz des Mieters"
      c.legallyWorsensSpecificProtection]

private def emit (id subject outcome : String) (refs : List String) (g : Guard)
    (eventAt : Option Tick := none) : Branch String :=
  ⟨"577a-" ++ id, refs, subject, outcome, g, if g.established then eventAt else none⟩

def LocalOrdinance.findings (o : LocalOrdinance) (asOf : Moment) : List (Branch String) := [
  emit "waiting-term-within-delegated-limit" o.version "Die landesrechtlich bestimmte Kündigungssperrfrist liegt im unterstützten gesetzlichen Rahmen."
    [extensionSource, delegationSource] o.validWaitingPeriod,
  emit "ordinance-duration-within-delegated-limit" o.version "Die Verordnung bleibt für das bezeichnete Gebiet innerhalb ihrer gesetzlichen Höchstdauer."
    [delegationSource] o.validDuration,
  emit "ordinance-covered-in-the-checked-scope" o.version "Die bezeichnete Gebiets- und Fristbestimmung ist im modellierten Prüfungsumfang von der Ermächtigung gedeckt."
    [extensionSource, delegationSource] (o.covered asOf) (o.promulgation.when?.bind Moment.tick?)]

private def transactionRefs (b : WaitingBasis) : List String :=
  match b with
  | .ordinary .. => [baseSource]
  | .collective a => [baseSource, collectiveSource, a.kind.source, familySource, priorSource]
  | .earlierStart t => [baseSource, collectiveSource, t.early.kind.source, familySource, priorSource, earlierStartSource]

private def exceptions (a : CollectiveAct) (r : Review) : List (Branch String) :=
  let subject := r.premises.lease.key.subject
  [emit "family-or-household-excludes-collective-route" subject "Die Familien- oder Haushaltsausnahme schließt den erfassten Weg nach Absatz 1a aus."
     [familySource] (.all [a.meetsPrimaryConditions r.premises r.reference, a.familyOrHousehold]),
   emit "earlier-condominium-excludes-collective-route" subject "Vor der Überlassung begründetes Wohnungseigentum schließt den geprüften Weg nach Absatz 1a aus."
     [priorSource] (.all [a.meetsPrimaryConditions r.premises r.reference, a.establishedEarlierCondominium r.premises r.reference])]

def Review.findings (r : Review) : List (Branch String) :=
  let subject := r.premises.lease.key.subject
  let refs := transactionRefs r.history
  let root := [emit "waiting-period-trigger" subject "Der bezeugte Vorgang trägt den bezeichneten Beginn der gesetzlichen Sperrfrist."
      refs (r.history.scope r.premises r.reference) (r.history.start.when?.bind Moment.tick?),
    emit "statutory-bar" subject "Die Berufung auf den bezeichneten Kündigungsgrund ist bis zum Ablauf der gesetzlichen Dreijahresfrist gesperrt."
      refs r.statutoryBar (r.history.start.when?.bind Moment.tick?),
    emit "applicable-regional-bar" subject "Die Berufung auf den bezeichneten Kündigungsgrund ist im geprüften verlängerten Zeitraum gesperrt."
      (extensionSource :: delegationSource :: refs) r.regionalBar (r.history.start.when?.bind Moment.tick?),
    emit "no-bar-after-expiry" subject "Die für diesen Rechtsgrund einschlägige Kündigungsbeschränkung ist zum Prüfzeitpunkt abgelaufen."
      (extensionSource :: refs) r.elapsed r.reference.tick?]
  match r.history with
  | .ordinary .. => root
  | .collective a => root ++ exceptions a r
  | .earlierStart t => root ++ exceptions t.early r ++ [
    emit "existing-period-not-restarted-by-conversion" subject "Die spätere Begründung von Wohnungseigentum löst im geprüften Fall keinen neuen Fristbeginn aus."
      [earlierStartSource, t.early.kind.source] (t.qualified r.premises r.reference) (t.early.completed.when?.bind Moment.tick?)]

def LeaseClause.finding (c : LeaseClause) (r : Review) : Branch String :=
  emit "adverse-contract-clause-ineffective" (r.premises.lease.key.subject ++ " · " ++ c.id)
    "Die bezeichnete zum Nachteil des Mieters von dieser Kündigungsbeschränkung abweichende Vereinbarung ist unwirksam."
    [clauseSource] (c.invalid r)

namespace Examples

private def t (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip year month day, 0⟩
private def delivery := t 2026 1 12
private def transfer := t 2026 3 1
private def tick (m : Moment) : Tick := m.tick?.getD 0
private def key : LeaseRef := ⟨"Wohnraummiete W84","Wohnung Q","Vera V","Ari A"⟩
private def occupied : Area := ⟨.brandenburg,"Fiktive Gemeinde Havelblick",some "Teil Nord"⟩
private def lease : LeaseContext := ⟨key,⟨"Miete geschlossen",tick (t 2026 1 1),.yes⟩,
  ⟨tick (t 2026 1 1),none,tick (t 2040 1 1),.yes⟩,tick (t 2040 1 1),.residential,.yes,.yes,.yes⟩
private def apartment : Premises := ⟨lease,occupied,⟨key,key.thing,⟨"Wohnung tatsächlich überlassen",tick delivery,.yes⟩,.yes⟩,
  .occurred delivery,⟨none,.yes⟩⟩
private def condo : Condominium := ⟨key,"Gesondertes Blatt 28",.occurred (t 2026 2 3),.yes⟩
private def sold : CondominiumSale := ⟨condo,key,condo.unit,"Elif E",.occurred transfer,.yes⟩
private def sharedSale : CollectiveAct := ⟨key,.multiplePeople ["Linda L","Martin M"] .yes,.sale .yes,.occurred transfer,
  .no,.no,⟨none,.yes⟩⟩
private def usageCharge : CollectiveAct := {
  sharedSale with
  holders := .partnership "GbR L & M" .yes
  kind := .encumbrance "Eingetragenes dingliches Recht für diese Räume" .yes .yes }
private def earlier : Retiming := ⟨sharedSale,{condo with completed := .occurred (t 2030 4 1)},.yes⟩
private def ordinance : LocalOrdinance := ⟨"Fiktive Kündigungsschutzverordnung H",⟨.brandenburg,occupied.municipality,none⟩,.brandenburg,
  .occurred (t 2026 1 2),(t 2026 2 1).day,(t 2036 1 31).day,120,.yes,.yes,.yes,.yes,.yes⟩
private def regionalApplication : LocalApplication := ⟨ordinance,key,(t 2030 5 1).day,.yes,.yes⟩
private def ordinary (asOf : Moment) : Review := ⟨apartment,sold.buyer,asOf,.need,.yes,.ordinary sold .yes,⟨none,.yes⟩,.yes⟩
private def joint (asOf : Moment) : Review := {ordinary asOf with relyingParty := "Linda L", history := .collective sharedSale}
private def extended (asOf : Moment) : Review := {ordinary asOf with localRegime := ⟨some regionalApplication,.yes⟩}
private def invalidClause : LeaseClause := ⟨key,"Vorzeitiger Eigenbedarf trotz Sperre",.occurred (t 2026 2 20),.yes⟩
private def unknown (g : Guard) : Bool := !(g.established || g.established false)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem theDefaultPeriodAndQualifyingGroundAreIndependentlyTested :
  (ordinary (t 2029 3 1)).statutoryBar.established ∧ (ordinary (t 2029 3 2)).elapsed.established ∧
  ({ordinary (t 2029 2 2) with kind := .economicUse}).bar.established ∧
  ({ordinary (t 2029 2 2) with kind := .other}).bar.established false ∧
  ({ordinary (t 2029 2 2) with history := .ordinary {sold with completed := .occurred (t 2026 1 30)} .yes}).bar.established false ∧
  (invalidClause.invalid (ordinary (t 2029 3 1))).established := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem theCollectiveRoutesKeepTheFamilyHouseholdAndPriorOwnershipExceptions :
  (joint (t 2027 10 1)).bar.established ∧
  ({joint (t 2027 10 1) with history := .collective usageCharge}).bar.established ∧
  ({joint (t 2027 10 1) with history := .collective {sharedSale with everyoneBelongsToSameFamily := .yes}}).bar.established false ∧
  ({joint (t 2027 10 1) with history := .collective {sharedSale with everyoneBelongsToSameHousehold := .yes}}).bar.established false ∧
  ({joint (t 2027 10 1) with history := .collective {sharedSale with
    earlierCondominium := ⟨some {condo with completed := .occurred (t 2026 1 2)},.yes⟩}}).bar.established false ∧
  unknown ({joint (t 2027 10 1) with history := .collective {sharedSale with everyoneBelongsToSameFamily := .unknown}}).bar := by decide

theorem theOrdinanceLifetimeAndTenantWaitingPeriodHaveIndependentLimits :
  (ordinance.covered (t 2030 5 1)).established ∧
  ({ordinance with lastInForce := (t 2036 2 1).day}).validDuration.established false ∧
  ({ordinance with lastInForce := (t 2036 2 1).day}).validWaitingPeriod.established ∧
  ({ordinance with prescribedMonths := 121}).validWaitingPeriod.established false ∧
  ({ordinance with prescribedMonths := 121}).validDuration.established ∧
  ({ordinance with issuedBy := .sachsen}.covered (t 2030 5 1)).established false ∧
  unknown ({ordinance with namesEnablingProvision := .unknown}.covered (t 2030 5 1)) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem anEarlierCollectiveTransferStillStartsTheTermWhenTheApartmentsAreLaterConverted :
  (earlier.qualified apartment (t 2030 5 2)).established ∧
  lastDay (.earlierStart earlier) 120 = some (t 2036 3 1).day ∧
  ({extended (t 2036 3 1) with history := .earlierStart earlier}).regionalBar.established ∧
  ({extended (t 2036 3 2) with history := .earlierStart earlier}).elapsed.established ∧
  unknown ({ordinary (t 2030 5 2) with localRegime := {}}).elapsed := by decide

theorem theMaximumRegionalPeriodAndAdverseAgreementAreIndependentOfTheCurrentProtection :
  ({ordinary (t 2036 3 2) with localRegime := {}}).elapsed.established ∧
  unknown ({ordinary (t 2036 3 1) with localRegime := {}}).elapsed ∧
  (invalidClause.invalid (ordinary (t 2026 2 22))).established ∧
  (invalidClause.invalid (ordinary (t 2036 3 2))).established ∧
  unknown ({invalidClause with legallyWorsensSpecificProtection := .unknown}.invalid (ordinary (t 2036 3 2))) := by decide

private def welfare : AccommodationScope := ⟨key,.recognizedPrivateWelfareProvider,.yes,.yes⟩
private def welfareLease : Premises := {
  apartment with
  lease := {lease with kind := .nonResidentialRooms}
  institutionalLease := ⟨some welfare,.yes⟩ }

set_option maxRecDepth 8192 in
theorem certainAccommodationProvidersAreCoveredForTheirQualifyingLeases :
  ({ordinary (t 2028 9 1) with premises := welfareLease}).bar.established ∧
  ({ordinary (t 2028 9 1) with premises := {welfareLease with institutionalLease := ⟨none,.yes⟩}}).bar.established false := by decide

private def scenario (id explanation : String) (r : Review) (extra : List (Branch String) := []) : PackageCase :=
  ⟨"conversion-" ++ id, explanation, r.findings ++ extra, r.reference.tick?, [], []⟩
private def ordinanceScenario (id explanation : String) (o : LocalOrdinance) : PackageCase :=
  let reference := t 2030 5 2
  ⟨"conversion-" ++ id, explanation, o.findings reference, reference.tick?, [], []⟩

def cases : List PackageCase := [
  scenario "regular-last-day" "Ausdrücklich feststehende Wohnraummiete, Eigentumsbildung nach Überlassung und Veräußerung am 1. März 2026. Der Erwerber beruft sich am 1. März 2029 auf Eigenbedarf." (ordinary (t 2029 3 1))
    [invalidClause.finding (ordinary (t 2029 3 1))],
  scenario "regular-first-day-after" "Nach Ablauf des 1. März 2029 ist die örtliche Ausdehnung im vollständig geprüften Modell ausgeschlossen. Andere Wirksamkeitsfragen bleiben offen." (ordinary (t 2029 3 2)),
  scenario "uncovered-ground" "Der Erwerber stützt seine Kündigung auf eine behauptete Pflichtverletzung des Mieters. Ihr Vorliegen ist eine gesonderte Frage." {ordinary (t 2028 9 1) with kind := .other},
  scenario "withdrawn-sequence" "Eine bezeichnete Sachverhaltsvariante datiert die Veräußerung vor die Begründung des Wohnungseigentums. Dieser Schutzweg trägt dann keine Ableitung." {ordinary (t 2028 9 1) with history := .ordinary {sold with completed := .occurred (t 2026 1 30)} .yes},
  scenario "several" "Zwei verschieden zugeordnete Erwerber außerhalb derselben Familie oder desselben Haushalts haben die vermieteten Räume erworben." (joint (t 2028 9 1)),
  scenario "encumbrance" "Die Wohnung wurde zugunsten einer Personengesellschaft mit einem Recht belastet, dessen Ausübung den Vertragsgebrauch entzieht." {joint (t 2028 9 1) with history := .collective usageCharge},
  scenario "same-household" "Zwei Erwerber gehören demselben Haushalt an. Die Schutzroute nach Absatz 1a ist damit ausgeschlossen." {joint (t 2028 9 1) with history := .collective {sharedSale with everyoneBelongsToSameHousehold := .yes}},
  scenario "family-open" "Ob beide Erwerber derselben Familie angehören, bleibt offen. Weitere Tatsachen sind bestimmt." {joint (t 2028 9 1) with history := .collective {sharedSale with everyoneBelongsToSameFamily := .unknown}},
  scenario "condominium-before-handover" "Wohnungseigentum war vor der Überlassung an den Mieter entstanden. Die spätere gemeinsame Belastung eröffnet die untersuchte Schutzroute nicht." {joint (t 2028 9 1) with history := .collective {usageCharge with earlierCondominium := ⟨some {condo with completed := .occurred (t 2026 1 2)},.yes⟩}},
  ordinanceScenario "local-valid-duration-for-fictional-area" "Die ausdrücklich fiktive Verordnung setzt bei unterstellter Zuständigkeit und sonstiger Rechtmäßigkeit die Verordnungsgeltung und die Sperrfrist auf je zehn Jahre." ordinance,
  ordinanceScenario "local-excess-duration" "Die ausdrücklich fiktive Verordnung bestimmt zehn Jahre Schutzfrist und soll einen Tag zu lange gelten." {ordinance with lastInForce := (t 2036 2 1).day},
  ordinanceScenario "local-excess-waiting-term" "Die ausdrücklich fiktive Verordnung bleibt in ihrer Geltungsdauer innerhalb von zehn Jahren und bestimmt eine Kündigungssperrfrist von 121 Monaten." {ordinance with prescribedMonths := 121},
  ordinanceScenario "legal-basis-citation-open" "Beide Zeitgrenzen sind eingehalten. Ob die fiktive Landesverordnung ihre Rechtsgrundlage tatsächlich angibt, bleibt ungeklärt." {ordinance with namesEnablingProvision := .unknown},
  scenario "ten-years-last-day" "Bei einer fiktiven wirksamen Landesbestimmung wurde die Wohnung 2026 an mehrere Personen veräußert und 2030 in Wohnungseigentum umgewandelt. Die zehnjährige Sperre wird für den früheren Beginn am letzten Tag geprüft." {extended (t 2036 3 1) with history := .earlierStart earlier},
  scenario "ten-years-first-day-after" "Erster Tag nach der aus dem früheren Vorgang abgeleiteten fiktiven Zehnjahresfrist. Die spätere Umwandlung führt zu keinem Neustart." {extended (t 2036 3 2) with history := .earlierStart earlier},
  scenario "local-rule-open" "Relevante Gebietsbestimmung oder Landesrecht fehlen. Die gesetzliche Dreijahresfrist ist abgelaufen, die verlängerte Frist bleibt offen." {ordinary (t 2030 5 2) with localRegime := {}},
  scenario "outside-any-extension" "Der Tag nach dem längstmöglichen Fristablauf ist erreicht. Das maßgebliche Landesrecht ist weiterhin offen. Die schon früher abgeschlossene Abrede bleibt bei belegtem Nachteil unwirksam." {ordinary (t 2036 3 2) with localRegime := {}}
    [invalidClause.finding (ordinary (t 2036 3 2))],
  scenario "clause-before-sale" "Eine nachweislich nachteilige Abrede wurde vor der Veräußerung abgeschlossen. Der Tatbestand zu einer tatsächlich begonnenen Sperrfrist ist zu diesem Prüfpunkt noch nicht erfüllt." (ordinary (t 2026 2 22))
    [invalidClause.finding (ordinary (t 2026 2 22))],
  scenario "statutory-housing-program" "Geprüfte Räume eines anerkannten privaten Trägers für Menschen mit dringendem Wohnungsbedarf. Der entsprechend anwendbare Schutz erfasst das Mietverhältnis im bezeichneten Umfang." {ordinary (t 2028 9 1) with premises := welfareLease}]

end Examples

def package : Package := ⟨"tenant-conversion-protection", "Kündigungsschutz bei Wohnungsumwandlung und Landesermächtigung (§ 577a BGB)", Examples.cases⟩

end GermanLegalLean.BGB.TenantConversionProtection
