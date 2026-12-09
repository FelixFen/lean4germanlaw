import GermanLegalLean.Statutes.BGB.RentCapAndDesignation
import GermanLegalLean.Statutes.BGB.TenantConversionProtection

namespace GermanLegalLean.BGB.ResidentialLeaseScope

open LeaseObligationsAndRentReduction (LeaseContext LeaseRef)
open PerformanceBreach (Occurrence Record)

abbrev generalSource := "bgb.549.1.1.general-lease-rules-subject-to-residential-deviations"
abbrev exclusionSource := "bgb.549.2.1.scope-of-special-residential-exclusions"
abbrev temporarySource := "bgb.549.2.1.1.only-temporary-use"
abbrev furnishedSource := "bgb.549.2.1.2.furnished-part-of-landlords-own-dwelling"
abbrev lastingSource := "bgb.549.2.1.2.lasting-family-or-household-use-exception"
abbrev welfareSource := "bgb.549.2.1.3.housing-leased-by-qualifying-provider"
abbrev noticeSource := "bgb.549.2.1.3.purpose-and-exemption-explained-at-formation"
abbrev dormitorySource := "bgb.549.3.1.student-and-youth-halls"

private def fact (source label : String) (evidence : Evidence) : Guard := .fact label evidence [source]
private def openFact (source label : String) : Guard := fact source label .unknown

private def observedForFormation (e formation : Occurrence) (source label : String) : Guard :=
  match e.established, formation.established with
  | .yes, .yes =>
    if e.name.isEmpty then openFact source (label ++ " für den konkret bezeichneten Vorgang")
    else e.observed formation.atTime label [source]
  | .yes, missing => fact source (label ++ " zum bezeugten Vertragsschluss") missing
  | value, _ => fact source label value

inductive Provision where
  | initialRent | rentIncreases | objectionNotice | ordinaryTermination | easedTermination
  | extraordinaryWithStatutoryNotice | hardshipObjection | fixedTerm | fixedTermSpecialNotice
  | preemption | condominiumConversion | terminationForm | extraordinaryWithoutNotice
  | partialTermination | ordinaryNoticePeriods | otherStatutoryNoticeRules | otherFixedTermSpecialRules
  deriving BEq, Repr

def Provision.label : Provision → String
  | .initialRent => "§§ 556d–556g"
  | .rentIncreases => "§§ 557–561"
  | .objectionNotice => "§ 568 Abs. 2"
  | .ordinaryTermination => "§ 573"
  | .easedTermination => "§ 573a"
  | .extraordinaryWithStatutoryNotice => "§ 573d Abs. 1"
  | .hardshipObjection => "§§ 574–574c"
  | .fixedTerm => "§ 575"
  | .fixedTermSpecialNotice => "§ 575a Abs. 1"
  | .preemption => "§ 577"
  | .condominiumConversion => "§ 577a"
  | .terminationForm => "§ 568 Abs. 1"
  | .extraordinaryWithoutNotice => "§ 569"
  | .partialTermination => "§ 573b"
  | .ordinaryNoticePeriods => "§ 573c"
  | .otherStatutoryNoticeRules => "§ 573d Abs. 2 und 3"
  | .otherFixedTermSpecialRules => "§ 575a Abs. 2–4"

def Provision.paragraphTwo : Provision → Bool
  | .terminationForm | .extraordinaryWithoutNotice | .partialTermination
  | .ordinaryNoticePeriods | .otherStatutoryNoticeRules | .otherFixedTermSpecialRules => false
  | _ => true

def Provision.paragraphThree : Provision → Bool
  | .objectionNotice | .hardshipObjection | .terminationForm | .extraordinaryWithoutNotice | .partialTermination
  | .ordinaryNoticePeriods | .otherStatutoryNoticeRules | .otherFixedTermSpecialRules => false
  | _ => true

structure ForLease where
  lease : LeaseRef
  assessedAt : Tick
  deriving Repr

def ForLease.matching (reference : ForLease) (lease : LeaseContext) (atTime : Tick) (source : String)
    (guard : Guard) : Guard :=
  if reference.lease == lease.key && reference.assessedAt == atTime then guard
  else openFact source "Beleg zur konkret bezeichneten Miete und dem zugeordneten Prüfzeitpunkt fehlt"

structure TemporaryUse where
  reference : ForLease
  contractedOnlyForTemporaryUse : Evidence := .unknown
  deriving Repr

def TemporaryUse.applies (t : TemporaryUse) (lease : LeaseContext) (atTime : Tick) : Guard :=
  t.reference.matching lease atTime temporarySource
    (fact temporarySource "Der Wohnungsmietvertrag ist rechtlich nur auf vorübergehenden Gebrauch gerichtet"
      t.contractedOnlyForTemporaryUse)

structure FurnishedRoom where
  reference : ForLease
  partOfLandlordsOwnOccupiedDwelling : Evidence := .unknown
  landlordOwesPredominantFurnishing : Evidence := .unknown
  letForLastingUseWithFamily : Evidence := .unknown
  letForLastingUseWithEstablishedHousehold : Evidence := .unknown
  deriving Repr

def FurnishedRoom.lastingUse (room : FurnishedRoom) : Guard := .any [
  fact lastingSource "Der Raum ist dem Mieter zum dauernden Gebrauch mit seiner Familie überlassen" room.letForLastingUseWithFamily,
  fact lastingSource "Der Raum ist dem Mieter zum dauernden Gebrauch mit einem auf Dauer angelegten gemeinsamen Haushalt überlassen"
    room.letForLastingUseWithEstablishedHousehold]

def FurnishedRoom.applies (room : FurnishedRoom) (lease : LeaseContext) (atTime : Tick) : Guard :=
  room.reference.matching lease atTime furnishedSource (.all [
    fact furnishedSource "Der gemietete Raum ist Teil der vom Vermieter selbst bewohnten Wohnung" room.partOfLandlordsOwnOccupiedDwelling,
    fact furnishedSource "Der Vermieter hat den konkreten Raum überwiegend mit Einrichtungsgegenständen auszustatten"
      room.landlordOwesPredominantFurnishing,
    .deny room.lastingUse])

inductive ProviderKind where
  | publicLegalPerson | recognizedPrivateWelfareProvider | other | unknown | disputed
  deriving Repr

structure WelfareHousing where
  reference : ForLease
  kind : ProviderKind
  legallyClassifiedAtFormation : Evidence := .unknown
  underlyingLease : LeaseRef
  underlyingConclusion : Occurrence
  leasedToHousePeopleWithUrgentNeed : Evidence := .unknown
  notice : Occurrence
  noticeRecipient : String
  informedAtConclusion : Evidence := .unknown
  purposeExplained : Evidence := .unknown
  exclusionsExplained : Evidence := .unknown
  underlyingLeaseCoversThisSublet : Evidence := .unknown
  deriving Repr

def WelfareHousing.scope (w : WelfareHousing) (lease : LeaseContext) : Guard := .all [
  (match w.kind with
   | .publicLegalPerson | .recognizedPrivateWelfareProvider =>
     fact welfareSource "Der Vermieter ist beim Vertragsschluss eine der bezeichneten Trägergruppen" w.legallyClassifiedAtFormation
   | .other => .deny (fact welfareSource "Der Vermieter gehört rechtlich zu einer anderen Trägergruppe" w.legallyClassifiedAtFormation)
   | .unknown => openFact welfareSource "Trägereigenschaft beim Vertragsschluss ist offen"
   | .disputed => fact welfareSource "Trägereigenschaft beim Vertragsschluss ist streitig" .disputed),
  .check "Die Anmietung durch den Träger ist als eigener Vertrag bezeichnet"
    (!w.underlyingLease.contract.isEmpty && w.underlyingLease.contract != lease.key.contract &&
      !w.underlyingLease.landlord.isEmpty && w.underlyingLease.landlord != lease.key.landlord &&
      w.underlyingLease.tenant == lease.key.landlord && !w.underlyingLease.thing.isEmpty),
  (if w.underlyingLease.thing == lease.key.thing then .top else
    fact welfareSource "Der vorgelagerte Mietvertrag umfasst den konkret überlassenen Teil des Wohnraums"
      w.underlyingLeaseCoversThisSublet),
  observedForFormation w.underlyingConclusion lease.formation welfareSource "Anmietung durch den bezeichneten Träger",
  fact welfareSource "Die Anmietung dieses Raums bezweckt seine Überlassung an Personen mit dringendem Wohnungsbedarf"
    w.leasedToHousePeopleWithUrgentNeed]

def WelfareHousing.informed (w : WelfareHousing) (lease : LeaseContext) : Guard := .all [
  (if w.noticeRecipient.isEmpty then openFact noticeSource "Empfänger des Hinweises bleibt zu belegen"
   else .check "Hinweis betrifft den Mieter des konkret geprüften Wohnraummietvertrags" (w.noticeRecipient == lease.key.tenant)),
  observedForFormation w.notice lease.formation noticeSource "Hinweis an den bezeichneten Mieter zum Vertragsschluss",
  fact noticeSource "Der Hinweis wurde diesem Mieter bei dem konkreten Vertragsschluss erteilt" w.informedAtConclusion,
  fact noticeSource "Der Hinweis bezeichnete den einschlägigen Zweck des Wohnraums" w.purposeExplained,
  fact noticeSource "Der Hinweis bezeichnete die Ausnahme von den genannten Mietvorschriften" w.exclusionsExplained]

def WelfareHousing.applies (w : WelfareHousing) (lease : LeaseContext) (atTime : Tick) : Guard :=
  w.reference.matching lease atTime welfareSource (.all [w.scope lease, w.informed lease])

inductive HallKind where
  | student | youth | other | unknown | disputed
  deriving Repr

structure Hall where
  reference : ForLease
  kind : HallKind
  legallyClassified : Evidence := .unknown
  deriving Repr

def Hall.applies (h : Hall) (lease : LeaseContext) (atTime : Tick) : Guard :=
  h.reference.matching lease atTime dormitorySource (match h.kind with
  | .student | .youth => fact dormitorySource "Wohnraum liegt rechtlich in einem Studenten- oder Jugendwohnheim" h.legallyClassified
  | .other => .deny (fact dormitorySource "Wohnraum liegt rechtlich in einer anderen Wohnform" h.legallyClassified)
  | .unknown => openFact dormitorySource "Qualifikation des konkreten Wohnheims ist offen"
  | .disputed => fact dormitorySource "Qualifikation des konkreten Wohnheims ist streitig" .disputed)

structure Review where
  lease : LeaseContext
  atTime : Tick
  temporary : Record TemporaryUse := {}
  furnished : Record FurnishedRoom := {}
  welfare : Record WelfareHousing := {}
  hall : Record Hall := {}
  deriving Repr

def Review.residential (f : Review) (source : String) : Guard :=
  .all [f.lease.residential source,
    match f.lease.formation.established with
    | .yes | .no => f.lease.contract f.atTime source
    | undecided => .all [
      fact source "Vertragsschluss in der geprüften Wohnraumakte" undecided,
      fact source "Der Mietvertrag ist für diese Parteien rechtlich geschlossen" f.lease.legallyAConcludedLease,
      fact source "Der Mietvertrag fällt zeitlich unter die geprüfte Fassung" f.lease.pinnedRegimeApplies]]

def Review.generalRules (f : Review) (residentialDeviationForQuestion : Evidence) : Guard := .all [
  f.residential generalSource,
  .deny (fact generalSource "Für dieselbe Prüfung enthält §§ 549–577a eine abweichende Wohnraummietregel"
    residentialDeviationForQuestion)]

def Review.temporaryCondition (f : Review) : Guard :=
  f.temporary.guard "Mietzweck nur vorübergehender Gebrauch" [temporarySource] (·.applies f.lease f.atTime)

def Review.furnishedCondition (f : Review) : Guard :=
  f.furnished.guard "Tatbestand des möblierten Raums in der Vermieterwohnung" [furnishedSource, lastingSource]
    (·.applies f.lease f.atTime)

def Review.welfareCondition (f : Review) : Guard :=
  f.welfare.guard "Wohlfahrts- oder öffentlich-rechtlicher Träger mit zugeordnetem Hinweis" [welfareSource, noticeSource]
    (·.applies f.lease f.atTime)

def Review.hallCondition (f : Review) : Guard :=
  f.hall.guard "Festgestellter Wohnraum in Studenten- oder Jugendwohnheim" [dormitorySource] (·.applies f.lease f.atTime)

def Review.excludesByParagraphTwo (f : Review) (p : Provision) : Guard :=
  if p.paragraphTwo then
    .all [f.residential exclusionSource, .any [f.temporaryCondition, f.furnishedCondition, f.welfareCondition]]
  else .bottom

def Review.excludesByParagraphThree (f : Review) (p : Provision) : Guard :=
  if p.paragraphThree then .all [f.residential dormitorySource, f.hallCondition] else .bottom

def Review.excludes (f : Review) (p : Provision) : Guard :=
  .any [f.excludesByParagraphTwo p, f.excludesByParagraphThree p]

def Review.withinForProvision (f : Review) (p : Provision) : Guard :=
  .all [f.residential generalSource, .deny (f.excludes p)]

private def matchesInitialRentTime (f : Review) (conclusion : AvoidanceGrounds.Observation) : Guard :=
  .all [
    (match f.lease.formation.established with
     | .yes => .check "Für die Anfangsmiete ist die Wohnraumakte beim Vertragsschluss zu prüfen"
         (f.atTime == f.lease.formation.atTime)
     | other => fact exclusionSource "Zeitanker des Vertragsschlusses in der Wohnraumakte" other),
    match conclusion with
    | .occurred moment =>
      match moment.tick? with
      | some t => .check "Anfangsmiete und Wohnraumakte verwenden denselben Vertragsschluss" (t == f.atTime)
      | none => openFact exclusionSource "Zeitanker der geprüften Anfangsmiete"
    | .absent => .bottom
    | .unknown => openFact exclusionSource "Abschluss in der Akte zur Anfangsmiete"
    | .disputed => fact exclusionSource "Abschluss in der Akte zur Anfangsmiete ist streitig" .disputed]

def Review.checkInitialRent (f : Review) (c : RentCapAndDesignation.InitialRentCase)
    (r : RentCapAndDesignation.RegulationReview) (above : Bool) : Guard := .all [
  .check "Anfangsmiete und Mietsache sind derselben Wohnraumakte zugeordnet"
    (c.agreement == f.lease.key.contract && c.property == f.lease.key.thing),
  f.withinForProvision .initialRent, matchesInitialRentTime f c.conclusion, c.scope r, c.compareToCap above]

private def matchesConversionReview (f : Review) (r : TenantConversionProtection.Review) : Guard :=
  match f.lease.formation.established, r.premises.lease.formation.established with
  | .yes, .yes => .all [
    .check "Kündigungssperre und Wohnraumakte verwenden denselben Vertragsschluss"
      (f.lease.formation.atTime == r.premises.lease.formation.atTime &&
        f.lease.formation.name == r.premises.lease.formation.name),
    r.bar]
  | .no, _ | _, .no => .bottom
  | .disputed, _ | _, .disputed =>
    fact exclusionSource "Vertragsschluss für die Prüfung der Kündigungssperre ist streitig" .disputed
  | _, _ => openFact exclusionSource "Derselbe Vertragsschluss für die Prüfung der Kündigungssperre"

def Review.checkConversionBar (f : Review) (r : TenantConversionProtection.Review) : Guard := .all [
  .check "Kündigungssperre und Wohnraumakte betreffen dieselben Parteien und dieselbe Mietsache"
    (f.lease.key == r.premises.lease.key),
  f.withinForProvision .condominiumConversion, r.kind.covered,
  (match r.reference.tick? with
   | some t => .check "Kündigungssperre und Wohnraumakte verwenden denselben Prüfzeitpunkt" (t == f.atTime)
   | none => openFact exclusionSource "Kalendarischer Zeitpunkt der Prüfung der Kündigungssperre"),
  matchesConversionReview f r]

theorem anExclusionRefutesTheConnectedInitialRentDecision (f : Review) (c : RentCapAndDesignation.InitialRentCase)
    (r : RentCapAndDesignation.RegulationReview) (above : Bool)
    (excluded : (f.excludes .initialRent).Holds true) : (f.checkInitialRent c r above).Holds false :=
  Or.inr (Or.inl (Or.inr excluded))

theorem anExclusionRefutesTheConnectedConversionBar (f : Review) (r : TenantConversionProtection.Review)
    (excluded : (f.excludes .condominiumConversion).Holds true) : (f.checkConversionBar r).Holds false :=
  Or.inr (Or.inl (Or.inr excluded))

private def reason (id : String) (refs : List String) (f : Review) (outcome : String) (guard : Guard) : Branch String :=
  ⟨"549-" ++ id, refs, f.lease.key.subject, outcome, guard, if guard.established then some f.atTime else none⟩

def Review.generalRule (f : Review) (deviation : Evidence) : Branch String :=
  reason "general-lease-law-for-this-question" [generalSource] f
    "Für diese Frage des Wohnraummietvertrags gelten die allgemeinen Mietregeln der §§ 535–548." (f.generalRules deviation)

def Review.findings (f : Review) (p : Provision) : List (Branch String) :=
  [reason ("excluded-by-paragraph-two-" ++ p.label) [exclusionSource, temporarySource, furnishedSource, lastingSource, welfareSource, noticeSource] f
      s!"Für dieses Wohnraummietverhältnis ist {p.label} nach § 549 Abs. 2 ausgeschlossen." (f.excludesByParagraphTwo p),
   reason ("excluded-by-paragraph-three-" ++ p.label) [dormitorySource] f
      s!"Für dieses Wohnraummietverhältnis ist {p.label} nach § 549 Abs. 3 ausgeschlossen." (f.excludesByParagraphThree p),
   reason ("no-section-549-exclusion-" ++ p.label) [exclusionSource, dormitorySource] f
      s!"§ 549 Abs. 2 und 3 lassen für dieses Mietverhältnis den Anwendungsbereich von {p.label} bestehen." (f.withinForProvision p)]

def Review.initialRentRule (f : Review) (rent : RentCapAndDesignation.InitialRentCase)
    (regulation : RentCapAndDesignation.RegulationReview) : Branch String :=
  reason "initial-rent-exceeds-cap-in-scope" [exclusionSource, dormitorySource, RentCapAndDesignation.rentSource] f
    "Die Anfangsmiete überschreitet im konkret erfassten Wohnraummietverhältnis die nach § 556d geprüfte Grenze."
    (f.checkInitialRent rent regulation true)

def Review.conversionRule (f : Review) (termination : TenantConversionProtection.Review) : Branch String :=
  reason "conversion-bar-in-scope" [exclusionSource, dormitorySource, TenantConversionProtection.baseSource] f
    "Der bezeichneten Kündigung steht im konkret erfassten Wohnraummietverhältnis die Sperre nach § 577a entgegen."
    (f.checkConversionBar termination)

namespace Examples

open AvoidanceGrounds (Moment)

private def moment (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip year month day, 0⟩
private def tick (m : Moment) := m.tick?.getD 0
private def formation := moment 2028 7 1
private def evaluation := moment 2029 7 1
private def lease : LeaseContext :=
  ⟨⟨"Miete R-27", "Raum Q27", "Vermieterin V27", "Mieter M27"⟩, ⟨"Abschluss R27", tick formation, .yes⟩,
    ⟨tick formation, none, tick evaluation, .yes⟩, tick evaluation, .residential, .yes, .yes, .yes⟩
private def ordinary : Review := ⟨lease, tick formation, ⟨none, .yes⟩, ⟨none, .yes⟩, ⟨none, .yes⟩, ⟨none, .yes⟩⟩
private def reference := ForLease.mk lease.key (tick formation)
private def temporary : Review := { ordinary with temporary := ⟨some ⟨reference,.yes⟩,.yes⟩ }
private def room : FurnishedRoom := ⟨reference, .yes, .yes, .no, .no⟩
private def furnished : Review := { ordinary with furnished := ⟨some room,.yes⟩ }
private def family : Review := { furnished with furnished := ⟨some {room with letForLastingUseWithFamily := .yes},.yes⟩ }
private def household : Review := { furnished with
  furnished := ⟨some {room with letForLastingUseWithEstablishedHousehold := .yes},.yes⟩ }
private def uncertainHousehold : Review := { furnished with
  furnished := ⟨some {room with letForLastingUseWithEstablishedHousehold := .unknown},.yes⟩ }
private def student : Review := { ordinary with hall := ⟨some ⟨reference,.student,.yes⟩,.yes⟩ }
private def youth : Review := { student with hall := ⟨some ⟨reference,.youth,.yes⟩,.yes⟩ }
private def publicProvider : WelfareHousing := {
  reference
  kind := .publicLegalPerson
  legallyClassifiedAtFormation := .yes
  underlyingLease := ⟨"Hauptmiete Haus H", "Haus H einschließlich Raum Q27", "Eigentümer E", lease.key.landlord⟩
  underlyingConclusion := ⟨"Hauptmiete abgeschlossen", tick (moment 2028 5 1), .yes⟩
  leasedToHousePeopleWithUrgentNeed := .yes
  notice := ⟨"Zweck und Ausnahmekatalog erklärt", tick formation, .yes⟩
  noticeRecipient := lease.key.tenant
  informedAtConclusion := .yes
  purposeExplained := .yes
  exclusionsExplained := .yes
  underlyingLeaseCoversThisSublet := .yes }
private def welfare (w : WelfareHousing := publicProvider) : Review := { ordinary with welfare := ⟨some w,.yes⟩ }
private def background : RentCapAndDesignation.RegulationReview := {
  designation := {
    id := "Fiktive Mietpreisverordnung F"
    area := ⟨.hessen, "Fiktive Gemeinde A", none⟩
    issuingLand := .hessen
    examined := .occurred (moment 2027 9 10)
    asOf := evaluation
    startsOn := .found (moment 2027 10 1).day
    expiry := .firstDayExcluded (moment 2030 1 1).day
    content := .areaDesignation
    applicableEnablingAct := .yes
    justifiedByThisProvision := .yes
    isActOfStateGovernment := .yes
    isRegulation := .yes }
  market := ⟨⟨.hessen, "Fiktive Gemeinde A", none⟩,.yes,.yes,.yes,.yes,.yes,.yes,.yes⟩
  reasoning := ⟨"Fiktive Mietpreisverordnung F",⟨.hessen, "Fiktive Gemeinde A", none⟩,.yes,.yes,.yes⟩
  otherEnactmentRequirementsForThisDesignation := .yes }
private def stipulation : RentCapAndDesignation.InitialRentCase := {
  agreement := lease.key.contract
  property := lease.key.thing
  area := background.designation.area
  conclusion := .occurred formation
  asOf := evaluation
  forResidentialSpace := .yes
  legallyLocatedInTheDesignatedArea := .yes
  evaluatedInitialRentBearsOnThisContract := .yes
  noSpecialRuleChangingThisCap := .yes
  comparableRentMonthlyCents := .found 80000
  initialRentMonthlyCents := .found 90000
  rentAmountsLegallyComparableUnder558Two := .yes }
private def transfer : TenantConversionProtection.CondominiumSale :=
  ⟨⟨lease.key, "Wohnungseigentum W27", .occurred (moment 2028 8 1),.yes⟩, lease.key, "Wohnungseigentum W27", "Erwerber Z27",
    .occurred (moment 2028 10 1),.yes⟩
private def eviction : TenantConversionProtection.Review := {
  premises := ⟨lease,background.designation.area,⟨lease.key,lease.key.thing,⟨"Raum überlassen",tick formation,.yes⟩,.yes⟩,
    .occurred formation,⟨none,.yes⟩⟩
  relyingParty := transfer.buyer
  reference := evaluation
  kind := .need
  legalRelationToTheConveyance := .yes
  history := .ordinary transfer .yes
  localRegime := ⟨none,.yes⟩
  chronologicalInputsLegallyEstablished := .yes }
private def ordinaryAtReview : Review := {ordinary with atTime := tick evaluation}
private def hallAtReview : Review := {ordinaryAtReview with hall := ⟨some ⟨⟨lease.key,tick evaluation⟩,.student,.yes⟩,.yes⟩}
private def stillOpen (g : Guard) := !(g.established || g.established false)

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem generalLawRequiresTheSameQuestionToLackAResidentialDeviation :
  (ordinary.generalRules .no).established ∧ (ordinary.generalRules .yes).established false ∧
  stillOpen (ordinary.generalRules .unknown) := by decide

theorem durationAndProtectedHouseholdRequireTheirOwnFindings :
  (temporary.excludes .hardshipObjection).established ∧ (furnished.excludes .initialRent).established ∧
  (family.withinForProvision .initialRent).established ∧ (household.withinForProvision .initialRent).established ∧
  stillOpen (uncertainHousehold.withinForProvision .initialRent) := by decide

theorem bothInstitutionalWarningsAndTheSubletLinkMatter :
  ((welfare publicProvider).excludes .objectionNotice).established ∧
  ((welfare {publicProvider with kind := .recognizedPrivateWelfareProvider}).excludes .objectionNotice).established ∧
  ((welfare {publicProvider with purposeExplained := .no}).excludes .objectionNotice).established false ∧
  stillOpen ((welfare {publicProvider with exclusionsExplained := .unknown}).excludes .objectionNotice) ∧
  stillOpen ((welfare {publicProvider with underlyingLeaseCoversThisSublet := .unknown}).excludes .objectionNotice) ∧
  ((welfare {publicProvider with underlyingLeaseCoversThisSublet := .no}).excludes .objectionNotice).established false := by decide

theorem provisionalDatesDoNotReplaceEvidenceOfTheInstitutionalLeaseOrNotice :
  stillOpen ((welfare {publicProvider with notice := ⟨"",tick evaluation,.unknown⟩}).excludes .objectionNotice) ∧
  stillOpen ((welfare {publicProvider with underlyingConclusion := ⟨"",tick evaluation,.unknown⟩}).excludes .objectionNotice) ∧
  ((welfare {publicProvider with notice := ⟨"Hinweis erst danach",tick evaluation,.yes⟩}).excludes .objectionNotice).established false := by decide

theorem hallAndTemporaryUseHaveDifferentReferences :
  (student.excludes .fixedTerm).established ∧ (youth.excludes .preemption).established ∧
  (student.withinForProvision .objectionNotice).established ∧ (student.withinForProvision .hardshipObjection).established ∧
  (temporary.excludes .objectionNotice).established ∧ (temporary.excludes .hardshipObjection).established ∧
  (temporary.withinForProvision .otherStatutoryNoticeRules).established ∧
  (temporary.withinForProvision .otherFixedTermSpecialRules).established ∧
  (temporary.withinForProvision .ordinaryNoticePeriods).established := by decide

theorem sameRentAndOrdinanceGiveDifferentDecisionsForTheFurnishedRoom :
  (ordinary.checkInitialRent stipulation background true).established ∧
  (furnished.checkInitialRent stipulation background true).established false ∧
  (family.checkInitialRent stipulation background true).established ∧
  stillOpen (uncertainHousehold.checkInitialRent stipulation background true) ∧
  stillOpen (ordinary.checkInitialRent { stipulation with conclusion := .unknown } background true) := by decide

theorem conversionBarRequiresConfirmedFormationAndTheRightHousingScope :
  (ordinaryAtReview.checkConversionBar eviction).established ∧
  (hallAtReview.checkConversionBar eviction).established false ∧
  stillOpen (ordinaryAtReview.checkConversionBar {eviction with premises := {eviction.premises with lease :=
    {lease with formation := ⟨"Vorläufiger Anker", tick (moment 2028 6 25), .unknown⟩}}}) := by decide

private def demo (id description : String) (f : Review) (branches : List (Branch String)) : PackageCase :=
  ⟨"wohnform-" ++ id, description, branches, some f.atTime, [], []⟩

def cases : List PackageCase := [
  demo "allgemeine-regeln" "Für den konkreten allgemeinen mietrechtlichen Anspruch ist eine abweichende Wohnraummietvorschrift ausgeschlossen."
    ordinary [ordinary.generalRule .no],
  demo "abweichung-offen" "Für einen allgemeinen mietrechtlichen Anspruch bleibt eine abweichende Wohnraummietvorschrift zu prüfen."
    ordinary [ordinary.generalRule .unknown],
  demo "nur-voruebergehender-gebrauch" "Die mit dem Vermieter vereinbarte Miete ist ausdrücklich auf vorübergehenden Gebrauch beschränkt."
    temporary (temporary.findings .hardshipObjection ++ temporary.findings .ordinaryNoticePeriods),
  demo "zimmer-in-vermieterwohnung" "Das allein überlassene Zimmer liegt in der selbst bewohnten Wohnung der Vermieterin. Sie schuldet die überwiegende Ausstattung. Die parallel beurteilte Anfangsmiete beträgt 900 Euro bei 800 Euro Vergleichsmiete."
    furnished (furnished.findings .initialRent ++ [furnished.initialRentRule stipulation background]),
  demo "familie-im-moeblierten-zimmer" "Wird dasselbe Zimmer zum dauernden Gebrauch mit der Familie überlassen, greift die Ausnahme für das möblierte Zimmer nicht. Die Anfangsmiete bleibt dieselbe."
    family (family.findings .initialRent ++ [family.initialRentRule stipulation background]),
  demo "gemeinsamer-haushalt" "Das Zimmer ist zum dauernden Gebrauch in einem auf Dauer angelegten gemeinsamen Haushalt überlassen."
    household (household.findings .initialRent),
  demo "dauerhaushalt-offen" "Festgestellt sind die Pflichten zur Ausstattung. Offen ist die Überlassung für den dauerhaft gemeinsamen Haushalt."
    uncertainHousehold (uncertainHousehold.findings .initialRent ++ [uncertainHousehold.initialRentRule stipulation background]),
  demo "amtliche-ueberlassung" "Der öffentlich-rechtliche Träger hat ein Haus für akuten Wohnungsbedarf angemietet und daraus das erfasste Zimmer überlassen. Bei Vertragsschluss hat er Zweck und Ausnahme erläutert."
    (welfare publicProvider) ((welfare publicProvider).findings .objectionNotice),
  demo "traeger-hinweis-unvollstaendig" "Beim Trägervertrag wurde der Zweck mitgeteilt. Ein Hinweis auf die dadurch einschlägigen Ausnahmen ist ausdrücklich ausgeblieben."
    (welfare {publicProvider with exclusionsExplained := .no})
    ((welfare {publicProvider with exclusionsExplained := .no}).findings .objectionNotice),
  demo "traeger-hinweiszeit-offen" "Zweck und Ausnahmen sind in der Akte beschrieben. Ein rechtzeitiger Hinweis an den Mieter ist noch nicht belegt."
    (welfare {publicProvider with notice := ⟨"",tick evaluation,.unknown⟩})
    ((welfare {publicProvider with notice := ⟨"",tick evaluation,.unknown⟩}).findings .objectionNotice),
  demo "studentenwohnheim" "Der Wohnraum liegt in einem Studentenwohnheim. Geprüft werden der Zeitmietvertrag, der Hinweis auf das Widerspruchsrecht und der Widerspruch selbst."
    student (student.findings .fixedTerm ++ student.findings .objectionNotice ++ student.findings .hardshipObjection),
  demo "jugendwohnheim" "Wohnraum in einem Jugendwohnheim unterliegt im geprüften Ausschnitt der Ausnahme vom gesetzlichen Vorkaufsrecht."
    youth (youth.findings .preemption),
  demo "normale-anfangsmiete" "In einer fiktiv ausgewiesenen Gemeinde liegt die Anfangsmiete von 900 Euro bei 800 Euro Vergleichsmiete über der bundesgesetzlichen Grenze von 880 Euro. Alle geprüften Wohnraumausnahmen sind ausgeschlossen."
    ordinary [ordinary.initialRentRule stipulation background],
  demo "umwandlung-normale-wohnung" "Die Räume wurden nach Überlassung zu Wohnungseigentum und veräußert. Ein innerhalb der Sperre liegender Eigenbedarfsgrund wird im regulären Wohnraummietvertrag geprüft."
    ordinaryAtReview [ordinaryAtReview.conversionRule eviction],
  demo "umwandlung-studentenwohnheim" "Dieselben Zeitpunkte und derselbe Kündigungsgrund werden für zugeordneten Wohnraum im Studentenwohnheim geprüft."
    hallAtReview (hallAtReview.findings .condominiumConversion ++ [hallAtReview.conversionRule eviction])]

end Examples

def package : Package := ⟨"residential-lease-scope", "Anwendungsbereich des Wohnraummietrechts nach § 549 BGB", Examples.cases⟩

end GermanLegalLean.BGB.ResidentialLeaseScope
