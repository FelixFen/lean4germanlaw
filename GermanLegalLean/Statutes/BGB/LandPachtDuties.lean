import GermanLegalLean.Statutes.BGB.PachtEnding

namespace GermanLegalLean.BGB.LandPachtDuties

open AvoidanceGrounds (Moment Observation)
open PachtContracts (PachtRef Review LandReview PachtEnding RentTerms branch fact gap relate sameMoment)
open PachtEnding (WorkdayCalendar)

abbrev handoverSource := "bgb.586.1.1.landlord-handover-fit-for-contractual-use"
abbrev maintainSource := "bgb.586.1.1.landlord-maintenance-of-fitness"
abbrev repairsSource := "bgb.586.1.2.tenant-performs-ordinary-repairs-at-own-cost"
abbrev manageSource := "bgb.586.1.3.tenant-manages-properly"
abbrev defectsSource := "bgb.586.2.1.corresponding-defects-rules-and-limits"
abbrev burdensSource := "bgb.586a.1.landlord-bears-burdens-on-leased-object"
abbrev endPaymentSource := "bgb.587.1.1.pacht-payable-at-end"
abbrev periodPaymentSource := "bgb.587.1.2.periodic-rent-first-workday-after-period"
abbrev personalSource := "bgb.587.2.1.personal-inability-does-not-exempt"
abbrev creditSource := "bgb.587.2.2.credit-landlord-savings-and-other-benefits"
abbrev thirdSource := "bgb.587.2.2.no-rent-while-third-party-possession-prevents-grant"

def during (r : Review) (land : LandReview) (source : String) : Guard :=
  .all [land.land r,r.during source]

inductive RepairKind where
  | buildings | paths | ditches | drainage | fences | other
  deriving Repr

def RepairKind.label : RepairKind → String
  | .buildings => "Wohn- und Wirtschaftsgebäude"
  | .paths => "Wege"
  | .ditches => "Gräben"
  | .drainage => "Dränungen"
  | .fences => "Einfriedigungen"
  | .other => "Andere Arbeiten"

structure RepairReview where
  ref : PachtRef
  checkedAt : Moment
  work : String
  kind : RepairKind
  legallyOrdinaryRepairHere : Evidence := .unknown
  maintainsContractuallyUsableCondition : Evidence := .unknown
  deriving Repr

def RepairReview.ordinary (d : RepairReview) (r : Review) : Guard :=
  r.atSameTime d.ref d.checkedAt repairsSource (.all [
    .check "Genau die betroffenen Arbeiten an der Pachtsache sind bezeichnet" !d.work.isEmpty,
    fact repairsSource ("Gewöhnliche Ausbesserung der Pachtsache im geprüften Umfang · " ++ d.kind.label)
      d.legallyOrdinaryRepairHere])

def RepairReview.tenantOwes (d : RepairReview) (r : Review) (land : LandReview) : Guard :=
  .all [during r land repairsSource,d.ordinary r]

def RepairReview.landlordOwes (d : RepairReview) (r : Review) (land : LandReview) : Guard :=
  r.atSameTime d.ref d.checkedAt maintainSource (.all [during r land maintainSource,
    .check "Genau die betroffenen Arbeiten an der Pachtsache sind bezeichnet" !d.work.isEmpty,
    fact maintainSource "Die Arbeit dient der Erhaltung in einem zum vertragsmäßigen Gebrauch geeigneten Zustand"
      d.maintainsContractuallyUsableCondition,
    .deny (d.ordinary r)])

structure ManagementReview where
  ref : PachtRef
  reviewedAt : Moment
  courseOfConduct : String
  evidencedProperManagement : Evidence := .unknown
  deriving Repr

def ManagementReview.complies (m : ManagementReview) (r : Review) (land : LandReview) : Guard :=
  r.atSameTime m.ref m.reviewedAt manageSource (.all [
    during r land manageSource,.check "Die untersuchte Bewirtschaftung der Pachtsache ist konkret bezeichnet" !m.courseOfConduct.isEmpty,
    fact manageSource "Die untersuchte Bewirtschaftung entspricht dem konkret beurteilten rechtlichen Maßstab" m.evidencedProperManagement])

inductive DefectsTarget where
  | useLoss536One | temporaryEnergy536OneA | guarantee536Two | thirdRight536Three
  | damageOrExpense536a | priorKnowledge536b | notice536c | exclusion536d
  | residentialDeviation536Four | unrelated
  deriving Repr

def DefectsTarget.inScope : DefectsTarget → Bool
  | .residentialDeviation536Four | .unrelated => false
  | _ => true

def DefectsTarget.label : DefectsTarget → String
  | .useLoss536One => "§ 536 Abs. 1"
  | .temporaryEnergy536OneA => "§ 536 Abs. 1a"
  | .guarantee536Two => "§ 536 Abs. 2"
  | .thirdRight536Three => "§ 536 Abs. 3"
  | .damageOrExpense536a => "§ 536a"
  | .priorKnowledge536b => "§ 536b"
  | .notice536c => "§ 536c"
  | .exclusion536d => "§ 536d"
  | .residentialDeviation536Four => "§ 536 Abs. 4"
  | .unrelated => "andere Mietvorschrift"

structure DefectsReview where
  ref : PachtRef
  checkedAt : Moment
  defect : String
  rule : DefectsTarget
  appliesCorrespondinglyToThisDefect : Evidence := .unknown
  deriving Repr

def DefectsReview.applies (f : DefectsReview) (r : Review) (land : LandReview) : Guard :=
  r.atSameTime f.ref f.checkedAt defectsSource (.all [
    land.land r,.check "Sach- oder Rechtsmangel im beurteilten Umfang ist bezeichnet" !f.defect.isEmpty,
    .check "Die angefragte Norm steht im Gewährleistungsverweis des § 586" f.rule.inScope,
    fact defectsSource "Die Anwendung dieser Norm in der konkret bezeichneten Sach- oder Rechtsmängelfrage ist rechtlich zugeordnet"
      f.appliesCorrespondinglyToThisDefect])

structure LandBurden where
  ref : PachtRef
  assessedAt : Moment
  burden : String
  legallyRestsOnThisHolding : Evidence := .unknown
  deriving Repr

def LandBurden.owed (b : LandBurden) (r : Review) (land : LandReview) : Guard :=
  r.atSameTime b.ref b.assessedAt burdensSource (.all [
    land.land r,.check "Die einzelne Last ist bezeichnet" !b.burden.isEmpty,
    fact burdensSource "Gerade diese Last ruht rechtlich auf der bezeichneten Pachtsache" b.legallyRestsOnThisHolding])

structure PachtInstallment where
  ref : PachtRef
  atTime : Moment
  name : String
  firstDateAfterPeriod : Deadlines.Date
  legallyBilledByThisInterval : Evidence := .unknown
  deriving Repr

def paymentCalendar (cal : WorkdayCalendar) : WorkdayCalendar :=
  let orderedDays := cal.days.foldr (fun entry rest => entry :: rest.filter (·.date != entry.date)) []
  let entries := orderedDays.map fun entry =>
    let reports := cal.days.filter (·.date == entry.date)
    let hasWorkday := reports.any (·.legallyAWorkday == .yes)
    let excludesWorkday := reports.any (·.legallyAWorkday == .no)
    let dayEvidence :=
      if reports.any (·.legallyAWorkday == .disputed) || (hasWorkday && excludesWorkday) then Evidence.disputed
      else if hasWorkday then .yes else if excludesWorkday then .no else .unknown
    {entry with legallyAWorkday := dayEvidence}
  {cal with days := entries}

def PachtInstallment.applies (p : PachtInstallment) (r : Review) (land : LandReview)
    (terms : RentTerms) (cal : WorkdayCalendar) : Guard :=
  r.atSameTime p.ref p.atTime periodPaymentSource (.all [
    land.land r, terms.owed r,
    .check "Der beurteilte Bemessungsabschnitt ist konkret bezeichnet" !p.name.isEmpty,
    fact periodPaymentSource "Pacht ist nach genau diesem rechtswirksam abgegrenzten Zeitabschnitt bemessen" p.legallyBilledByThisInterval,
    (paymentCalendar cal).withNth r .landPachtPayment periodPaymentSource p.firstDateAfterPeriod 1 fun date =>
      .check s!"Erster rechtlich maßgeblicher Werktag ist erreicht · {Deadlines.dateText date}"
        ((⟨date,0⟩ : Moment).noLaterThan r.asOf)])

def PachtInstallment.dueAt (p : PachtInstallment) (cal : WorkdayCalendar) : Option Tick :=
  ((PachtEnding.nthWorkday p.firstDateAfterPeriod 1 (paymentCalendar cal).days).toOption.bind fun d => (⟨d,0⟩ : Moment).tick?)

structure EndPayment where
  ending : PachtEnding
  noPeriodicAssessment : Evidence := .unknown
  deriving Repr

def EndPayment.due (e : EndPayment) (r : Review) (land : LandReview) (terms : RentTerms) : Guard := .all [
  land.land r,terms.owed r,e.ending.proven r endPaymentSource,
  fact endPaymentSource "Für die konkret vereinbarte Pacht gilt Belassung bis Pachtende ohne Bemessung nach Zeitabschnitten"
    e.noPeriodicAssessment]

structure PreventedUse where
  ref : PachtRef
  assessedAt : Moment
  affectedPeriod : String
  personallyPreventedFromUsing : Evidence := .unknown
  deriving Repr

def PreventedUse.personal (p : PreventedUse) (r : Review) (land : LandReview) (terms : RentTerms) : Guard :=
  r.atSameTime p.ref p.assessedAt personalSource (.all [
    during r land personalSource,terms.owed r,
    .check "Der beurteilte Nutzungszeitraum ist bezeichnet" !p.affectedPeriod.isEmpty,
    fact personalSource "Konkrete Ausübung des Nutzungsrechts scheitert aus einem Grund in der Person des Pächters"
      p.personallyPreventedFromUsing])

structure LandlordOffset where
  ref : PachtRef
  reviewedAt : Moment
  affectedPeriod : String
  actualSavingsCents : Nat
  actualOtherUseBenefitsCents : Nat
  bothCausedByThisNonuseAndLegallyValued : Evidence := .unknown
  deriving Repr

def LandlordOffset.credit (s : LandlordOffset) : Nat := s.actualSavingsCents + s.actualOtherUseBenefitsCents

def LandlordOffset.applies (s : LandlordOffset) (p : PreventedUse)
    (r : Review) (land : LandReview) (terms : RentTerms) : Guard :=
  r.atSameTime s.ref s.reviewedAt creditSource (
    if s.affectedPeriod != p.affectedPeriod then gap creditSource "Konkrete Ersparnis und Vorteile im geprüften Zeitraum derselben Nichtnutzung"
    else .all [p.personal r land terms,
      fact creditSource "Wert der tatsächlich ersparten Aufwendungen und der tatsächlich erlangten anderweitigen Vorteile ist zugeordnet"
        s.bothCausedByThisNonuseAndLegallyValued])

structure ThirdPartyPossession where
  ref : PachtRef
  reviewedAt : Moment
  thirdParty : String
  usageGrantedByLandlord : Observation
  landlordUnableToGrantUseBecauseOfThis : Evidence := .unknown
  deriving Repr

def ThirdPartyPossession.exempts (p : ThirdPartyPossession) (r : Review) (land : LandReview) : Guard :=
  r.atSameTime p.ref p.reviewedAt thirdSource (.all [
    during r land thirdSource,
    .check "Empfänger der anderweitigen Überlassung ist ein konkret bestimmter Dritter"
      (!p.thirdParty.isEmpty && p.thirdParty != r.ref.landlord && p.thirdParty != r.ref.tenant),
    p.usageGrantedByLandlord.seen r.asOf "Der Verpächter hat den Gebrauch an diesen Dritten überlassen" [thirdSource],
    fact thirdSource "Gerade wegen dieser Überlassung kann der Verpächter den Gebrauch aktuell nicht gewähren"
      p.landlordUnableToGrantUseBecauseOfThis])

def handoverRule (r : Review) (land : LandReview) : Branch String :=
  branch "land-pacht-duties" "handover" "Der Verpächter hat die Pachtsache in für den Vertragsgebrauch geeignetem Zustand zu überlassen."
    r [handoverSource] (land.land r)

def maintainRule (r : Review) (land : LandReview) (d : RepairReview) : Branch String :=
  branch "land-pacht-duties" "landlord-maintains" "Der Verpächter schuldet die Erhaltung des vertragsgemäß geeigneten Zustands im geprüften Umfang."
    r [maintainSource] (d.landlordOwes r land)

def repairRule (r : Review) (land : LandReview) (d : RepairReview) : Branch String :=
  branch "land-pacht-duties" "tenant-repairs" "Der Pächter hat die konkret eingeordnete gewöhnliche Ausbesserung auf eigene Kosten durchzuführen."
    r [repairsSource] (d.tenantOwes r land)

def managementRule (r : Review) (land : LandReview) : Branch String :=
  branch "land-pacht-duties" "proper-management-owed" "Der Pächter ist zur ordnungsmäßigen Bewirtschaftung der Pachtsache verpflichtet."
    r [manageSource] (during r land manageSource)

def managementComplianceRule (r : Review) (land : LandReview) (m : ManagementReview) : Branch String :=
  branch "land-pacht-duties" "proper-management-observed" "Die konkret bezeichnete tatsächliche Bewirtschaftung erfüllt den hierfür beurteilten rechtlichen Maßstab."
    r [manageSource] (m.complies r land)

def defectsRule (r : Review) (land : LandReview) (f : DefectsReview) : Branch String :=
  branch "land-pacht-duties" "corresponding-defects-rule" s!"{f.rule.label} wird in der genau bezeichneten Pachtmangelfrage entsprechend angewendet."
    r [defectsSource] (f.applies r land)

def burdenRule (r : Review) (land : LandReview) (b : LandBurden) : Branch String :=
  branch "land-pacht-duties" "landlord-bears-burden" "Der Verpächter trägt die auf der bezeichneten Pachtsache ruhende konkrete Last."
    r [burdensSource] (b.owed r land)

def periodPaymentRule (r : Review) (land : LandReview) (terms : RentTerms)
    (p : PachtInstallment) (c : WorkdayCalendar) : Branch String :=
  branch "land-pacht-duties" "periodic-due" "Für den geprüften Bemessungsabschnitt ist die anteilige Pacht am ersten rechtlich maßgeblichen Werktag danach zu zahlen."
    r [periodPaymentSource] (p.applies r land terms c) (p.dueAt c)

def endPaymentRule (r : Review) (land : LandReview) (terms : RentTerms) (e : EndPayment) : Branch String :=
  branch "land-pacht-duties" "end-due" "Die nach dieser Regel zu bewertende vereinbarte Pacht ist bei Beendigung zu entrichten."
    r [endPaymentSource] (e.due r land terms) (e.ending.ended.when?.bind (·.tick?))

def personalRule (r : Review) (land : LandReview) (terms : RentTerms) (p : PreventedUse) : Branch String :=
  branch "land-pacht-duties" "personal-inability" "Der persönlich bedingte Nutzungsausfall befreit den Pächter für sich genommen nicht von der Pacht."
    r [personalSource] (p.personal r land terms)

def creditRule (r : Review) (land : LandReview) (terms : RentTerms) (p : PreventedUse)
    (s : LandlordOffset) : Branch String :=
  let applicable := s.applies p r land terms
  let text := if applicable.established then
    s!"Für den bezeichneten Zeitraum rechnet der Verpächter ersparte Aufwendungen und anderweitige Vorteile von insgesamt {s.credit} Cent an."
    else "Tatsächlich ersparte Aufwendungen und tatsächlich erlangte andere Vorteile sind nach ihrer Feststellung anzurechnen."
  branch "land-pacht-duties" "landlord-offset" text r [creditSource] applicable

def thirdPartyRule (r : Review) (land : LandReview) (p : ThirdPartyPossession) : Branch String :=
  branch "land-pacht-duties" "exempt-when-other-possession" "Für die Dauer der konkret durch anderweitige Überlassung verursachten Unmöglichkeit der Gebrauchsgewährung ist die Pacht nicht zu entrichten."
    r [thirdSource] (p.exempts r land)

namespace Examples

open PachtContracts.Examples (day parcel review farmland)
open PachtEnding.Examples (civil)

private def repair : RepairReview := ⟨parcel,day 19,"Zaunlatten austauschen",.fences,.yes,.yes⟩
private def unrelatedConstruction : RepairReview := ⟨parcel,day 19,"Erstmaliger Bau einer privaten Gartensauna",.other,.no,.no⟩
private def actualManagement : ManagementReview := ⟨parcel,day 19,"Beobachtete Bewirtschaftung der Parzelle",.no⟩
private def regular : RentTerms := ⟨parcel,day 19,.yes⟩
private def loss : DefectsReview := ⟨parcel,day 19,"Überflutung als Sachmangel",.useLoss536One,.yes⟩
private def taxBurden : LandBurden := ⟨parcel,day 19,"Grundstückslast L",.yes⟩
private def paidAt : Moment := civil 2027 1 4
private def paidReview : Review := {review with asOf := paidAt}
private def paidLand : LandReview := {farmland with examinedAt := paidAt}
private def paidTerms : RentTerms := {regular with checkedAt := paidAt}
private def installment : PachtInstallment := ⟨parcel,paidAt,"Dezember 2026",(civil 2027 1 1).day,.yes⟩
private def calendar : WorkdayCalendar := ⟨parcel,paidAt,.landPachtPayment,"Leipzig",
  [⟨(civil 2027 1 1).day,.no⟩,⟨(civil 2027 1 2).day,.no⟩,⟨(civil 2027 1 3).day,.no⟩,⟨paidAt.day,.yes⟩],.yes⟩
private def disputedCalendar := {calendar with days := calendar.days ++ [PachtEnding.WorkdayEntry.mk paidAt.day .no]}
private def reversedConflict := {calendar with days := calendar.days.take 3 ++
  [PachtEnding.WorkdayEntry.mk paidAt.day .no,PachtEnding.WorkdayEntry.mk paidAt.day .yes]}
private def endPacht : EndPayment := ⟨⟨parcel,.occurred (civil 2026 12 31),"Wirksames Pachtende",.yes⟩,.yes⟩
private def sick : PreventedUse := ⟨parcel,day 19,"Geprüfte Dezemberwoche 3",.yes⟩
private def costs : LandlordOffset := ⟨parcel,day 19,sick.affectedPeriod,2300,1600,.yes⟩
private def conflictingUse : ThirdPartyPossession := ⟨parcel,day 19,"Erika",.occurred (day 16),.yes⟩
private def openBy (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

theorem ordinaryRepairsAndOtherMaintenanceKeepTheirRespectiveScope :
    (handoverRule review farmland).supported = true ∧ (repairRule review farmland repair).supported = true ∧
    (maintainRule review farmland repair).guard.established false = true ∧
    (maintainRule review farmland {repair with legallyOrdinaryRepairHere := .no}).supported = true ∧
    (maintainRule review farmland unrelatedConstruction).guard.established false = true ∧
    openBy (maintainRule review farmland {repair with legallyOrdinaryRepairHere := .unknown}).guard = true ∧
    (managementRule review farmland).supported = true ∧
    (managementComplianceRule review farmland actualManagement).guard.established false = true ∧
    (defectsRule review farmland loss).supported = true ∧
    (defectsRule review farmland {loss with rule := .residentialDeviation536Four}).guard.established false = true ∧
    (burdenRule review farmland taxBurden).supported = true := by decide

theorem paymentTimingAndObstaclesUseSeparateRules :
    (endPaymentRule paidReview paidLand paidTerms endPacht).eventAt = (civil 2026 12 31).tick? ∧
    (periodPaymentRule paidReview paidLand paidTerms installment calendar).eventAt = paidAt.tick? ∧
    openBy (periodPaymentRule paidReview paidLand paidTerms installment {calendar with days := calendar.days.drop 1}).guard = true ∧
    ((periodPaymentRule paidReview paidLand paidTerms installment disputedCalendar).guard.gaps.any (·.evidence == .disputed)) = true ∧
    ((periodPaymentRule paidReview paidLand paidTerms installment reversedConflict).guard.gaps.any (·.evidence == .disputed)) = true ∧
    installment.dueAt disputedCalendar = none ∧ installment.dueAt reversedConflict = none ∧
    (personalRule review farmland regular sick).supported = true ∧
    (creditRule review farmland regular sick costs).supported = true ∧ costs.credit = 3900 ∧
    (thirdPartyRule review farmland conflictingUse).supported = true ∧
    (thirdPartyRule review farmland {conflictingUse with landlordUnableToGrantUseBecauseOfThis := .no}).guard.established false = true := by decide

private def demo (id description : String) (r : Review) (findings : List (Branch String)) : PackageCase :=
  ⟨"LP-" ++ id,description,findings,r.asOf.tick?,[],
    ["Mangel, gewöhnliche Ausbesserung, Pachtumfang und Fälligkeitskalender sind rechtlich beurteilte Aktenmerkmale."]⟩

def cases : List PackageCase := [
  demo "GEBRAUCHSTAUGLICHE-UEBERLASSUNG" "Die konkrete Landpacht und die Überlassungspflicht sind zugeordnet." review
    [handoverRule review farmland,managementRule review farmland],
  demo "BEWIRTSCHAFTUNGSPFLICHT-VERLETZT" "Die Bewirtschaftungspflicht besteht. Das konkret beobachtete Verhalten verfehlt nach der bezeugten Beurteilung die Pflicht." review
    [managementRule review farmland,managementComplianceRule review farmland actualManagement],
  demo "GEWOEHNLICHE-AUSBESSERUNG" "Die Zaunreparatur ist im konkreten Umfang als gewöhnliche Ausbesserung beurteilt." review
    [repairRule review farmland repair,maintainRule review farmland repair],
  demo "ANDERE-ERHALTUNGSMASSNAHME" "Die betrachtete Erhaltung betrifft eine Arbeit außerhalb der gewöhnlichen Ausbesserung." review
    [maintainRule review farmland {repair with legallyOrdinaryRepairHere := .no}],
  demo "NEUBAU-OHNE-ERHALTUNGSBEZUG" "Der Neubau einer privaten Sauna dient nach dem Fallbefund nicht der Erhaltung des vertragsmäßigen Zustands." review
    [repairRule review farmland unrelatedConstruction,maintainRule review farmland unrelatedConstruction],
  demo "AUSBESSERUNGSART-OFFEN" "Ob die genau bezeichnete Ausbesserung als gewöhnlich einzuordnen ist, bleibt zu prüfen." review
    [maintainRule review farmland {repair with legallyOrdinaryRepairHere := .unknown}],
  demo "SACHMANGEL-MIETRECHTSVERWEIS" "Der Sachmangel ist rechtlich bezeichnet und die konkrete Regel zu § 536 Abs. 1 steht im Verweis." review
    [defectsRule review farmland loss],
  demo "WOHNRAUMABWEICHUNG-AUSSERHALB-VERWEIS" "Die ausgewählte Wohnraumspezialregel steht nicht im genannten Gewährleistungsverweis." review
    [defectsRule review farmland {loss with rule := .residentialDeviation536Four}],
  demo "LAST-AUF-PACHTSACHE" "Die rechtlich ausgewiesene Last ruht gerade auf der Pachtsache." review
    [burdenRule review farmland taxBurden],
  demo "FAELLIG-AN-PACHTENDE" "Die Pacht ist ohne periodische Bemessung vereinbart und das konkrete rechtliche Pachtende ist erreicht." paidReview
    [endPaymentRule paidReview paidLand paidTerms endPacht],
  demo "FAELLIG-NACH-ZEITABSCHNITT" "Die erste maßgebliche Werktagsbewertung ergibt für die periodische Pacht den 4. Januar." paidReview
    [periodPaymentRule paidReview paidLand paidTerms installment calendar],
  demo "WERKTAGSBEFUND-OFFEN" "Für den Anfang der möglichen Werktagsfolge fehlt eine rechtliche Einordnung." paidReview
    [periodPaymentRule paidReview paidLand paidTerms installment {calendar with days := calendar.days.drop 1}],
  demo "WERKTAGSBEFUND-STREITIG" "Die Akte enthält gegensätzliche Werktagsbefunde für denselben Tag." paidReview
    [periodPaymentRule paidReview paidLand paidTerms installment disputedCalendar],
  demo "PERSOENLICHE-VERHINDERUNG-UND-ANRECHNUNG" "Der Pächter kann aus einem persönlichen Grund nicht nutzen. Tatsächliche Ersparnis und anderweitiger Vorteil sind belegt." review
    [personalRule review farmland regular sick,creditRule review farmland regular sick costs],
  demo "UEBERLASSUNG-AN-DRITTEN" "Der Verpächter ist während der Überlassung an einen Dritten aktuell außerstande, dem Pächter die Nutzung zu gewähren." review
    [thirdPartyRule review farmland conflictingUse]
]

end Examples

def package : Package := ⟨"land-pacht-duties","Landpachtpflichten, Lasten und Zahlung nach §§ 586–587 BGB",Examples.cases⟩

end GermanLegalLean.BGB.LandPachtDuties
