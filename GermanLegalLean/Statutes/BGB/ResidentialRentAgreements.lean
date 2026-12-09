import GermanLegalLean.Statutes.BGB.ResidentialLeaseScope
import GermanLegalLean.Statutes.BGB.TenantImprovementsAndPenalty

namespace GermanLegalLean.BGB.ResidentialRentAgreements

open LeaseObligationsAndRentReduction (LeaseContext LeaseRef)
open AvoidanceGrounds (Moment Observation)
open TenantImprovementsAndPenalty (contractAt)
open Obligations (Datum)
open Deadlines (Date dateText)

abbrev agreedSource := "bgb.557.1.1.increase-agreed-during-tenancy"
abbrev graduatedSource := "bgb.557.2.1.future-rent-as-graduated-rent"
abbrev indexedSource := "bgb.557.2.1.future-rent-as-indexed-rent"
abbrev exclusiveSource := "bgb.557.3.1.unilateral-demand-under-sections-558-to-560"
abbrev contractualExclusionSource := "bgb.557.3.1.increase-excluded-by-agreement"
abbrev contextualExclusionSource := "bgb.557.3.1.increase-excluded-by-circumstances"
abbrev protectionSource := "bgb.557.4.1.adverse-rent-agreement-ineffective"

def premise (source label : String) (value : Evidence) : Guard := .fact label value [source]
def missing (source label : String) : Guard := premise source label .unknown

def issue (id : String) (sources : List String) (subject outcome : String) (g : Guard)
    (time : Option Tick) : Branch String :=
  ⟨id,sources,subject,outcome,g,if g.established then time else none⟩

inductive InstitutionalTenant where
  | publicLegalPerson (proven : Evidence)
  | recognisedWelfareProvider (proven : Evidence)
  | notQualifying | unknown | disputed
  deriving Repr

structure InstitutionalLeaseProof where
  lease : LeaseRef
  organisation : String
  category : InstitutionalTenant
  toLetRoomsToPersonsInUrgentHousingNeed : Evidence := .unknown
  legallyAroseOn : Datum Date := .unknown
  deriving Repr

inductive InstitutionalExtension where
  | documented (proof : InstitutionalLeaseProof)
  | expresslyExcluded | unknown | disputed
  deriving Repr

def earliestInstitutionalOrigin : Date := Std.Time.PlainDate.ofYearMonthDayClip 2019 1 1

def InstitutionalExtension.applies (e : InstitutionalExtension) (lease : LeaseContext) (asOf : Moment)
    (source : String) : Guard :=
  match e with
  | .documented p => .all [
      .check "Die Anmietung und der benannte Träger sind genau diesem Hauptmietvertrag zugeordnet"
        (p.lease == lease.key && p.organisation == lease.key.tenant && !p.organisation.isEmpty),
      (match lease.kind with
       | .residential | .nonResidentialRooms => premise source "Die konkrete Anmietung betrifft Räume" lease.identifiedKind
       | .otherProperty => .bottom
       | .unresolved => missing source "Die angemietete Sache ist als Raum oder Grundstück eingeordnet"
       | .disputed => premise source "Einordnung der konkret angemieteten Sache ist streitig" .disputed),
      (match p.category with
       | .publicLegalPerson known => premise source "Der Mieter ist eine juristische Person des öffentlichen Rechts" known
       | .recognisedWelfareProvider known => premise source "Der Mieter ist ein anerkannter privater Träger der Wohlfahrtspflege" known
       | .notQualifying => premise source "Der Mieter ist ein nach § 578 Abs. 3 erfasster Träger" .no
       | .unknown => missing source "Stellung des Trägers nach § 578 Abs. 3"
       | .disputed => premise source "Stellung des Trägers nach § 578 Abs. 3 ist streitig" .disputed),
      premise source "Die Anmietung dient der Wohnraumüberlassung an Personen mit dringendem Wohnungsbedarf"
        p.toLetRoomsToPersonsInUrgentHousingNeed,
      p.legallyAroseOn.checked "Rechtlich ermittelter Tag der Entstehung des konkreten Mietverhältnisses" [source] (fun arose =>
        .all [.check s!"Nach Art. 229 § 49 Abs. 3 EGBGB ist der Entstehungstag {dateText arose} frühestens der 1. Januar 2019"
            (compare earliestInstitutionalOrigin arose).isLE,
          .check "Das Mietverhältnis ist bis zum geprüften Zeitpunkt entstanden" (compare arose asOf.day).isLE])]
  | .expresslyExcluded => premise source "Es handelt sich um eine Anmietung nach § 578 Abs. 3" .no
  | .unknown => missing source "Entsprechende Anwendung für eine Anmietung nach § 578 Abs. 3"
  | .disputed => premise source "Entsprechende Anwendung nach § 578 Abs. 3 ist streitig" .disputed

structure Scope where
  residential : ResidentialLeaseScope.Review
  atTime : Moment
  institutional : InstitutionalExtension := .unknown
  deriving Repr

def Scope.lease (s : Scope) : LeaseContext := s.residential.lease

def Scope.timed (s : Scope) (source : String) : Guard :=
  match s.atTime.tick? with
  | some time => .all [contractAt s.lease time source,
      .check "Der Kalenderbezug und die Prüfung des Mietbereichs stimmen überein" (time == s.residential.atTime)]
  | none => missing source "Maßgeblicher Zeitpunkt kann dem Mietverhältnis zugeordnet werden"

def Scope.rentRules (s : Scope) (source : String) : Guard := .all [s.timed source, .any [
  s.residential.withinForProvision .rentIncreases,
  s.institutional.applies s.lease s.atTime source]]

def Scope.priceBrakeScope (s : Scope) (source : String) : Guard := .all [
  s.timed source, s.residential.withinForProvision .rentIncreases, s.residential.withinForProvision .initialRent]

def Scope.during (s : Scope) (event : Observation) (source : String) : Guard :=
  match event with
  | .occurred moment => match moment.tick? with
    | some tick => .all [contractAt s.lease tick source,
        s.lease.period.contains tick source "Der maßgebliche Vorgang liegt im laufenden Mietverhältnis"]
    | none => missing source "Die Zeit des konkreten Vorgangs ist dem Mietverhältnis zugeordnet"
  | .absent => premise source "Der konkrete mietbezogene Vorgang ist eingetreten" .no
  | .unknown => missing source "Zeitpunkt des konkreten mietbezogenen Vorgangs"
  | .disputed => premise source "Zeitpunkt des konkreten mietbezogenen Vorgangs ist streitig" .disputed

structure RentAgreement where
  lease : LeaseRef
  id : String
  landlord : String
  tenant : String
  component : String
  concluded : Observation := .unknown
  legallyMadeThisAgreement : Evidence := .unknown
  deriving Repr

def RentAgreement.bound (a : RentAgreement) (s : Scope) (source : String) : Guard := .all [
  s.rentRules source,
  .check "Vertrag, Parteien, Abrede und betroffene Mietkomponente sind konkret zugeordnet"
    (a.lease == s.lease.key && a.landlord == s.lease.key.landlord && a.tenant == s.lease.key.tenant &&
      !a.id.isEmpty && !a.component.isEmpty),
  a.concluded.seen s.atTime "Konkret bezeichnete Mietvereinbarung ist geschlossen" [source],
  premise source "Beide Parteien haben sich rechtlich über genau diese Änderung oder Mietregelung geeinigt"
    a.legallyMadeThisAgreement]

structure AgreedIncrease where
  agreement : RentAgreement
  previousRent : Datum Nat := .unknown
  increasedRent : Datum Nat := .unknown
  comparisonConcernsTheSameRent : Evidence := .unknown
  deriving Repr

def AgreedIncrease.permitted (x : AgreedIncrease) (s : Scope) : Guard := .all [
  x.agreement.bound s agreedSource, s.during x.agreement.concluded agreedSource,
  premise agreedSource "Beide Beträge beziehen sich auf dieselbe konkret erhöhte Mietkomponente"
    x.comparisonConcernsTheSameRent,
  x.previousRent.checked "Bisherige Miete in Eurocent" [agreedSource] (fun prior =>
    x.increasedRent.checked "Vereinbarte erhöhte Miete in Eurocent" [agreedSource] (fun higher =>
      .check s!"Die vereinbarten {higher} Cent liegen über den bisherigen {prior} Cent" (prior < higher)))]

def AgreedIncrease.finding (x : AgreedIncrease) (s : Scope) : Branch String :=
  issue "557-agreed-increase-during-the-tenancy" [agreedSource] (x.agreement.lease.subject ++ " · " ++ x.agreement.component)
    "Die Vertragsparteien haben während des Mietverhältnisses eine Erhöhung dieser Miete vereinbart."
    (x.permitted s) (x.agreement.concluded.when?.bind Moment.tick?)

inductive FutureKind where
  | graduated | indexed | other | unknown | disputed
  deriving BEq, Repr

def FutureKind.source : FutureKind → String
  | .graduated => graduatedSource
  | .indexed => indexedSource
  | _ => graduatedSource

def futureAgreement (a : RentAgreement) (choice expected : FutureKind) (s : Scope) : Guard :=
  let src := expected.source
  .all [a.bound s src,
    match choice with
    | .unknown => missing src "Gewählte Vereinbarungsart der künftigen Miethöhe"
    | .disputed => premise src "Gewählte Vereinbarungsart der künftigen Miethöhe ist streitig" .disputed
    | form => .check "Vereinbarung regelt künftige Miethöhe in der bezeichneten gesetzlichen Vertragsart"
        (form == expected && (expected == .graduated || expected == .indexed))]

def futureFindings (a : RentAgreement) (choice : FutureKind) (s : Scope) : List (Branch String) :=
  let subject := a.lease.subject ++ " · " ++ a.id
  let time := a.concluded.when?.bind Moment.tick?
  [issue "557-future-amount-may-be-agreed-as-graduated-rent" [graduatedSource] subject
      "Die Parteien wählen die nach § 557a vorgesehene Staffelmiete als Vertragsart der künftigen Miethöhe."
      (futureAgreement a choice .graduated s) time,
   issue "557-future-amount-may-be-agreed-as-indexed-rent" [indexedSource] subject
      "Die Parteien wählen die nach § 557b vorgesehene Indexmiete als Vertragsart der künftigen Miethöhe."
      (futureAgreement a choice .indexed s) time]

inductive IncreaseBasis where
  | comparativeRent558 | modernisation559 | simplified559c | heatingModernisation559e | operatingCosts560
  | other | unknown | disputed
  deriving BEq, Repr

def IncreaseBasis.withinStatutoryRoutes : IncreaseBasis → Guard
  | .comparativeRent558 | .modernisation559 | .simplified559c | .heatingModernisation559e | .operatingCosts560 =>
    premise exclusiveSource "Das Mieterhöhungsverlangen ist einem gesetzlichen Weg der §§ 558 bis 560 zugeordnet" .yes
  | .other => premise exclusiveSource "Das Mieterhöhungsverlangen ist einem gesetzlichen Weg der §§ 558 bis 560 zugeordnet" .no
  | .unknown => missing exclusiveSource "Die gesetzliche Grundlage des konkreten Erhöhungsverlangens ist bezeichnet"
  | .disputed => premise exclusiveSource "Gesetzlicher Weg für dieses Mieterhöhungsverlangen ist streitig" .disputed

def IncreaseBasis.appliesInScope (basis : IncreaseBasis) (s : Scope) : Guard := .all [
  basis.withinStatutoryRoutes,
  if basis == .heatingModernisation559e || basis == .operatingCosts560 then .all [
    s.timed exclusiveSource, s.residential.withinForProvision .rentIncreases,
    .assumed "Der Verweis auf §§ 558 bis 559d in § 578 Abs. 3 bezieht die eigenständigen Wege des § 559e und des § 560 nicht ein"
      true [exclusiveSource]]
  else s.rentRules exclusiveSource]

structure UnilateralDemand where
  lease : LeaseRef
  id : String
  landlord : String
  tenant : String
  made : Observation := .unknown
  concernsThisNonconsensualIncrease : Evidence := .unknown
  statutoryRoute : IncreaseBasis := .unknown
  requirementsOfThisRouteMet : Evidence := .unknown
  excludedByAgreement : Evidence := .unknown
  excludedByCircumstances : Evidence := .unknown
  deriving Repr

def UnilateralDemand.bound (d : UnilateralDemand) (s : Scope) : Guard := .all [
  s.rentRules exclusiveSource, s.during d.made exclusiveSource,
  .check "Erhöhungsverlangen gehört zu dem konkret bezeichneten Mietverhältnis und seinen Parteien"
    (d.lease == s.lease.key && d.landlord == s.lease.key.landlord && d.tenant == s.lease.key.tenant && !d.id.isEmpty),
  d.made.seen s.atTime "Konkretes Erhöhungsverlangen ist gestellt" [exclusiveSource],
  premise exclusiveSource "Die bezeichnete Erhöhung wird außerhalb einer einvernehmlichen Mietvereinbarung verlangt"
    d.concernsThisNonconsensualIncrease]

def UnilateralDemand.agreedExclusion (d : UnilateralDemand) : Guard :=
  premise contractualExclusionSource "Die Vertragsparteien haben die konkrete Erhöhung ausgeschlossen" d.excludedByAgreement

def UnilateralDemand.circumstantialExclusion (d : UnilateralDemand) : Guard :=
  premise contextualExclusionSource "Aus den Umständen ergibt sich für dieses konkrete Verlangen ein Ausschluss"
    d.excludedByCircumstances

def UnilateralDemand.permitted (d : UnilateralDemand) (s : Scope) : Guard := .all [
  d.bound s, d.statutoryRoute.appliesInScope s,
  .deny (.any [d.agreedExclusion,d.circumstantialExclusion]),
  premise exclusiveSource "Die eigenständigen Voraussetzungen des konkret geltend gemachten Erhöhungswegs sind erfüllt"
    d.requirementsOfThisRouteMet]

def UnilateralDemand.findings (d : UnilateralDemand) (s : Scope) : List (Branch String) :=
  let subject := d.lease.subject ++ " · " ++ d.id
  let time := d.made.when?.bind Moment.tick?
  [issue "557-nonconsensual-demand-within-statutory-basis" [exclusiveSource] subject
    "Der Vermieter kann die konkrete Erhöhung nach dem belegten gesetzlichen Weg verlangen."
    (d.permitted s) time,
   issue "557-nonconsensual-increase-precluded-by-agreement" [contractualExclusionSource] subject
    "Die betroffene Erhöhung ist durch die konkret festgestellte Vereinbarung ausgeschlossen."
    (.all [d.bound s,d.agreedExclusion]) time,
   issue "557-nonconsensual-increase-precluded-by-circumstances" [contextualExclusionSource] subject
    "Die Umstände ergeben den Ausschluss dieser konkreten Erhöhung."
    (.all [d.bound s,d.circumstantialExclusion]) time]

structure ProtectedRentClause where
  agreement : RentAgreement
  harmsTenantByDepartingFromThisProvision : Evidence := .unknown
  deriving Repr

def ProtectedRentClause.ineffectiveUnder (c : ProtectedRentClause) (s : Scope) (source : String) : Guard := .all [
  c.agreement.bound s source,
  premise source "Genau diese vereinbarte Abweichung von der geprüften Vorschrift gereicht dem Mieter zum Nachteil"
    c.harmsTenantByDepartingFromThisProvision]

def ProtectedRentClause.finding (c : ProtectedRentClause) (s : Scope) : Branch String :=
  issue "557-adverse-clause-is-ineffective" [protectionSource] (c.agreement.lease.subject ++ " · " ++ c.agreement.id)
    "Die zum Nachteil des Mieters von § 557 abweichende Abrede ist unwirksam."
    (c.ineffectiveUnder s protectionSource) s.atTime.tick?

namespace Examples

open Std.Time

private def day (m : Month.Ordinal) (d : Day.Ordinal) : Moment := ⟨PlainDate.ofYearMonthDayClip 2027 m d,0⟩
private def tick (m : Moment) : Tick := m.tick?.getD 0
private def key : LeaseRef := ⟨"Vertrag R20","Wohnung W40","Nina","Reto"⟩
private def lease : LeaseContext := ⟨key,⟨"Grundvertrag",tick (day 1 4),.yes⟩,
  ⟨tick (day 2 1),none,tick (day 7 28),.yes⟩,tick (day 7 28),.residential,.yes,.yes,.yes⟩
private def atDate := day 6 12
private def ordinary : ResidentialLeaseScope.Review :=
  ⟨lease,tick atDate,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩⟩
private def scope : Scope := ⟨ordinary,atDate,.expresslyExcluded⟩
private def temporary := {scope with residential := {ordinary with temporary := ⟨some ⟨⟨key,tick atDate⟩,.yes⟩,.yes⟩}}
private def business := {scope with residential := {ordinary with lease := {lease with kind := .nonResidentialRooms}}}
private def institutionalProof : InstitutionalLeaseProof :=
  ⟨key,key.tenant,.publicLegalPerson .yes,.yes,.found (Std.Time.PlainDate.ofYearMonthDayClip 2019 1 1)⟩
private def oldDate := Std.Time.PlainDate.ofYearMonthDayClip 2018 12 31
private def olderProof := {institutionalProof with legallyAroseOn := .found oldDate}
private def historicalLease := {lease with formation := ⟨"Vertragserklärung 2018",tick ⟨oldDate,0⟩,.yes⟩}
private def historicalBusiness := {business with residential := {business.residential with
  lease := {historicalLease with kind := .nonResidentialRooms}}}
private def institutional := {historicalBusiness with institutional := .documented institutionalProof}
private def olderInstitutional := {historicalBusiness with institutional := .documented olderProof}
private def agreement : RentAgreement := ⟨key,"Abrede E9",key.landlord,key.tenant,"monatliche Nettokaltmiete",
  .occurred (day 5 23),.yes⟩
private def increase : AgreedIncrease := ⟨agreement,.found 70000,.found 73000,.yes⟩
private def demand : UnilateralDemand := ⟨key,"Verlangen N9",key.landlord,key.tenant,.occurred (day 6 1),.yes,
  .comparativeRent558,.yes,.no,.no⟩
private def clause : ProtectedRentClause := ⟨{agreement with id := "Verpflichtung zur gesetzesfreien einseitigen Erhöhung"},.yes⟩
private def undecided (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 2300000
set_option maxRecDepth 8192

theorem agreed_increase_requires_running_tenancy_and_a_genuine_increase :
    (increase.permitted scope).established &&
    ({increase with agreement := {agreement with concluded := .occurred (day 1 16)}}.permitted scope).established false &&
    ({increase with increasedRent := .found 68000}.permitted scope).established false &&
    undecided ({increase with agreement := {agreement with legallyMadeThisAgreement := .unknown}}.permitted scope) &&
    (increase.permitted temporary).established false &&
    (increase.permitted business).established false &&
    (increase.permitted institutional).established &&
    (institutional.priceBrakeScope agreedSource).established false := by decide

theorem future_rent_instruments_are_separate_and_protective_clause_has_its_own_scope :
    (futureAgreement agreement .graduated .graduated scope).established &&
    (futureAgreement agreement .indexed .indexed scope).established &&
    (futureAgreement agreement .graduated .indexed scope).established false &&
    undecided (futureAgreement agreement .unknown .indexed scope) &&
    (clause.ineffectiveUnder scope protectionSource).established &&
    (clause.ineffectiveUnder business protectionSource).established false := by decide

theorem either_exclusion_blocks_an_otherwise_allowed_unilateral_demand :
    (demand.permitted scope).established &&
    ({demand with excludedByAgreement := .yes, excludedByCircumstances := .unknown}.permitted scope).established false &&
    ({demand with excludedByAgreement := .unknown, excludedByCircumstances := .yes}.permitted scope).established false &&
    undecided ({demand with excludedByAgreement := .unknown}.permitted scope) &&
    ({demand with statutoryRoute := .other}.permitted scope).established false &&
    undecided ({demand with requirementsOfThisRouteMet := .unknown}.permitted scope) := by decide

theorem institutional_extension_requires_legal_origin_on_or_after_2019_and_has_limited_routes :
    (increase.permitted institutional).established && (increase.permitted olderInstitutional).established false &&
    undecided (increase.permitted {institutional with institutional := .documented {institutionalProof with legallyAroseOn := .unknown}}) &&
    (demand.permitted institutional).established &&
    ({demand with statutoryRoute := .simplified559c}.permitted institutional).established &&
    ({demand with statutoryRoute := .heatingModernisation559e}.permitted institutional).established false &&
    ({demand with statutoryRoute := .operatingCosts560}.permitted institutional).established false &&
    ({demand with statutoryRoute := .operatingCosts560}.permitted scope).established := by decide

private def sample (id description : String) (findings : List (Branch String)) : PackageCase :=
  {id, description, asOf := atDate.tick?, findings,
    issues := ["Geprüft ist der konkrete Erhöhungsweg im Mietverhältnis. Die fachliche Bestimmung des einschlägigen gesetzlichen Anspruchs und die Bewertung weiterer Wirksamkeitshindernisse sind eigene Fragen."]}

def cases : List PackageCase := [
  sample "RVA-557-EINVERNEHMLICH" "Beide Parteien vereinbaren während der Mietzeit die Erhöhung der Nettokaltmiete von 700 auf 730 Euro."
    [increase.finding scope],
  sample "RVA-557-VOR-MIETZEIT" "Die Erhöhungsabrede wird vor Beginn der bestimmten Mietzeit getroffen."
    [({increase with agreement := {agreement with concluded := .occurred (day 1 16)}}).finding scope],
  sample "RVA-557-EINIGUNG-OFFEN" "Ob beide Parteien die Erhöhung tatsächlich vereinbart haben, bleibt offen."
    [({increase with agreement := {agreement with legallyMadeThisAgreement := .unknown}}).finding scope],
  sample "RVA-557-STAFFEL" "Die Parteien wählen eine Staffelmiete als Regelung der künftigen Miethöhe."
    (futureFindings agreement .graduated scope),
  sample "RVA-557-INDEX" "Die Parteien wählen eine Indexmiete als Regelung der künftigen Miethöhe."
    (futureFindings agreement .indexed scope),
  sample "RVA-557-GESETZLICHER-WEG" "Der Vermieter verlangt die Erhöhung auf Grundlage des § 558. Dessen eigene Voraussetzungen sind in diesem Fall als erfüllt festgestellt."
    (demand.findings scope),
  sample "RVA-557-ABREDEAUSSCHLUSS" "Ein Vertrag schließt die hier verlangte, ansonsten nach dem gesetzlichen Weg beurteilte Erhöhung aus."
    ({demand with excludedByAgreement := .yes}.findings scope),
  sample "RVA-557-UMSTAENDEAUSSCHLUSS" "Für die geltend gemachte Erhöhung ergibt sich der Ausschluss aus den bezeichneten Umständen."
    ({demand with excludedByCircumstances := .yes}.findings scope),
  sample "RVA-557-AUSSCHLUSS-OFFEN" "Ob die Parteien die verlangte Erhöhung vertraglich ausgeschlossen haben, ist offen."
    ({demand with excludedByAgreement := .unknown}.findings scope),
  sample "RVA-557-SONDERANMIETUNG" "Die qualifizierte Anmietung entstand am 1. Januar 2019. Die Vertragserklärung ist mit dem 31. Dezember 2018 erfasst."
    [increase.finding institutional],
  sample "RVA-557-SONDERANMIETUNG-ALTVERTRAG" "Das von einem qualifizierten Träger geschlossene Mietverhältnis entstand rechtlich am 31. Dezember 2018."
    [increase.finding olderInstitutional],
  sample "RVA-557-SONDERANMIETUNG-ANDERER-WEG" "Der Trägerfall fällt unter § 578 Abs. 3. Geprüft werden jeweils ein Verlangen nach § 558 und nach § 560."
    (demand.findings institutional ++ {demand with id := "Verlangen zu Betriebskosten", statutoryRoute := .operatingCosts560}.findings institutional),
  sample "RVA-557-AUSGENOMMENER-WOHNRAUM" "Wohnraum ist rechtlich nur für vorübergehenden Gebrauch vermietet."
    [increase.finding temporary],
  sample "RVA-557-NACHTEILIGE-KLAUSEL" "Die vertragliche Abweichung von § 557 benachteiligt den Wohnraummieter."
    [clause.finding scope]]

end Examples

def package : Package where
  id := "residential-rent-agreements"
  title := "Vereinbarte und gesetzliche Mieterhöhungswege (§ 557 BGB)"
  cases := Examples.cases

end GermanLegalLean.BGB.ResidentialRentAgreements
