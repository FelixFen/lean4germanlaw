import GermanLegalLean.Statutes.BGB.ResidentialRentAgreements
import GermanLegalLean.Statutes.BGB.LeaseNoticeEvidence
import GermanLegalLean.Statutes.BGB.Form

namespace GermanLegalLean.BGB.ComparativeRentNotice

open ResidentialRentAgreements (Scope UnilateralDemand ProtectedRentClause)
open LeaseObligationsAndRentReduction (LeaseRef)
open AvoidanceGrounds (Moment Observation)
open LeaseNoticeEvidence (Access)
open Obligations (Datum)
open Std.Time

abbrev textSource := "bgb.558a.1.1.increase-demand-in-text-form"
abbrev reasonsSource := "bgb.558a.1.1.reasoning-of-demand"
abbrev otherReasonSource := "bgb.558a.2.1.other-legally-sufficient-reasons-are-possible"
abbrev mirrorSource := "bgb.558a.2.1.1.rent-mirror-as-reason"
abbrev databaseSource := "bgb.558a.2.1.2.rent-database-as-reason"
abbrev expertSource := "bgb.558a.2.1.3.reasoned-sworn-public-expert-opinion"
abbrev comparisonsSource := "bgb.558a.2.1.4.three-distinct-comparable-dwellings"
abbrev qualifiedSource := "bgb.558a.3.1.disclose-relevant-current-qualified-mirror-data"
abbrev spanSource := "bgb.558a.4.1.amount-within-mirror-range-is-sufficient"
abbrev fallbackSource := "bgb.558a.4.2.other-mirror-when-no-current-mirror-at-declaration"
abbrev protectionSource := "bgb.558a.5.1.adverse-form-and-reasons-agreement-ineffective"

def premise (source label : String) (value : Evidence) : Guard := .fact label value [source]
def missing (source label : String) : Guard := premise source label .unknown

def issue (id : String) (sources : List String) (subject outcome : String) (g : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id,sources,subject,outcome,g,if g.established then time else none⟩

structure Demand where
  base : UnilateralDemand
  monthlyComponent : String
  formerMonthlyCents : Datum Nat := .unknown
  requestedMonthlyCents : Datum Nat := .unknown
  amountsReferToThisComponent : Evidence := .unknown
  claimedAccess : Observation := .unknown
  access : Option Access := none
  deriving Repr

def Demand.subject (d : Demand) : String := d.base.lease.subject ++ " · " ++ d.base.id

def Demand.identified (d : Demand) (s : Scope) (source : String) : Guard := .all [
  d.base.bound s,
  match d.base.statutoryRoute with
  | .comparativeRent558 => .top
  | .unknown => missing source "Das Verlangen ist dem Vergleichsmietenweg nach § 558 zugeordnet"
  | .disputed => premise source "Die Einordnung als Verlangen nach § 558 ist streitig" .disputed
  | _ => .check "Das Erhöhungsverlangen fällt unter § 558" false,
  .check "Die vom Verlangen betroffene monatliche Mietkomponente ist bezeichnet" !d.monthlyComponent.isEmpty]

def Demand.withAmounts (d : Demand) (source : String) (test : Nat → Nat → Guard) : Guard :=
  .all [premise source "Beide Monatsbeträge betreffen dieselbe Mietkomponente dieser Wohnung" d.amountsReferToThisComponent,
    d.formerMonthlyCents.checked "Bisherige monatliche Miete in Cent" [source] (fun old =>
      d.requestedMonthlyCents.checked "Verlangte monatliche Miete in Cent" [source] (fun requested =>
        if old < requested then test old requested
        else premise source "Die für dasselbe Erhöhungsverlangen belegten Beträge ergeben keine Erhöhung" .disputed))]

def Demand.accessGuard (d : Demand) (s : Scope) (source : String) : Guard := .all [d.identified s source,
  d.claimedAccess.seen s.atTime "Zugang des konkret bezeichneten Erhöhungsverlangens beim Mieter" [source],
  s.during d.claimedAccess source,
  match s.atTime.tick?, d.base.made.when?, d.claimedAccess.when? with
  | some asOf, some made, some reported =>
    let (review, proven) := Access.recorded d.access d.base.id d.base.tenant asOf source
    .all [review,
      match proven, reported.tick? with
      | some found, some claimed =>
        if found == claimed && made.noLaterThan reported then .top
        else premise source "Zugangszeitpunkt und Abgabezeitpunkt dieser Erklärung sind nicht widerspruchsfrei belegt" .disputed
      | _,_ => missing source "Kalenderbezug des rechtlich geprüften Zugangs dieser Erklärung"]
  | _,_,_ => missing source "Abgabe und Zugang dieses Verlangens sind zeitlich zugeordnet"]

/-- The state of the mirror market at the giving of the notice, as distinct from
    the landlord's choice and from the actual receipt time. -/
structure AtDeclaration where
  lease : LeaseRef
  notice : String
  measured : Moment
  deriving Repr

def AtDeclaration.bound (a : AtDeclaration) (d : Demand) (source : String) : Guard :=
  match d.base.made.when? with
  | some issued =>
    if a.lease == d.base.lease && a.notice == d.base.id && a.measured.noLaterThan issued && issued.noLaterThan a.measured
    then .top else missing source "Der Befund betrifft genau diese Wohnung, Erklärung und ihren Abgabezeitpunkt"
  | none => missing source "Abgabezeitpunkt des konkret geprüften Erhöhungsverlangens"

structure MirrorAvailability where
  checked : AtDeclaration
  currentMirrorAvailable : Evidence := .unknown
  deriving Repr

def MirrorAvailability.noneAvailable (a : MirrorAvailability) (d : Demand) : Guard := .all [
  a.checked.bound d fallbackSource,
  .deny (premise fallbackSource "Bei Abgabe ist ein einschlägiger Mietspiegel nach § 558c Abs. 3 oder § 558d Abs. 2 vorhanden"
    a.currentMirrorAvailable)]

inductive MirrorTrack where
  | current | outdated | comparableMunicipality | otherFallback
  deriving Repr

inductive MirrorAmounts where
  | span (lowerMonthlyCents upperMonthlyCents : Nat) (legallyComparableFigures : Evidence)
  | otherData (explainsClaimedRent : Evidence)
  | unknown | disputed
  deriving Repr

structure ApparentlyApplicableMirror where
  mirror : String
  track : MirrorTrack
  qualifiedForThisUse : Evidence := .unknown
  amounts : MirrorAmounts := .unknown
  deriving Repr

def ApparentlyApplicableMirror.fits (m : ApparentlyApplicableMirror) (d : Demand) : Guard :=
  match m.amounts with
  | .span low high checked =>
    if high < low then premise spanSource "Die Grenzen der bezeugten Mietspiegelspanne sind widersprüchlich" .disputed
    else .all [premise spanSource "Mietspiegelspanne und verlangte Miete sind rechtlich auf einheitlicher Monatsbasis zugeordnet" checked,
      d.withAmounts spanSource fun _ requested => .check
        s!"Die verlangten {requested} Cent liegen in der Spanne von {low} bis {high} Cent" (low ≤ requested && requested ≤ high)]
  | .otherData supports => premise mirrorSource "Die konkret in Bezug genommenen Mietspiegelangaben begründen die verlangte Miete" supports
  | .unknown => missing mirrorSource "Inhalt des angeführten Mietspiegels für diese Wohnung"
  | .disputed => premise mirrorSource "Mietspiegelangaben für diese Wohnung sind streitig" .disputed

def ApparentlyApplicableMirror.usable (m : ApparentlyApplicableMirror) (d : Demand)
    (availability : Option MirrorAvailability) : Guard := .all [
  .check "Der konkret im Schreiben herangezogene Mietspiegel ist bezeichnet" !m.mirror.isEmpty,
  premise mirrorSource "Der Mietspiegel ist rechtlich für die bezeichnete Wohnung und Begründungsart eingeordnet" m.qualifiedForThisUse,
  (match m.track with
   | .current => .top
   | _ => match availability with
     | some verified => verified.noneAvailable d
     | none => missing fallbackSource "Bestand einschlägig fortgeschriebener Mietspiegel im Zeitpunkt der Abgabe"),
  m.fits d]

structure ComparisonDwelling where
  dwelling : String
  describedAndComparableRent : Evidence := .unknown
  deriving Repr

private def comparisonEvidence (rows : List ComparisonDwelling) (name : String) : Evidence :=
  let eligible := (rows.filter (·.dwelling == name)).map (·.describedAndComparableRent)
  if eligible.contains .disputed || (eligible.contains .yes && eligible.contains .no) then .disputed
  else if eligible.contains .yes then .yes
  else if eligible.contains .unknown then .unknown else .no

def comparableDwellings (d : Demand) (rows : List ComparisonDwelling) (complete : Evidence) : Guard :=
  let names := ((rows.map (·.dwelling)).filter (fun name => !name.isEmpty && name != d.base.lease.thing)).eraseDups
  let records := names.map (comparisonEvidence rows)
  let proved := (records.filter (· == .yes)).length
  let possible := (records.filter (· != .no)).length
  if 3 ≤ proved then
    .check s!"{proved} verschiedene benannte und rechtlich vergleichbare Wohnungen mit entsprechenden Entgelten" true
  else if complete == .disputed || records.contains .disputed then
    premise comparisonsSource "Identität oder qualifizierender Befund einer der Vergleichswohnungen ist streitig" .disputed
  else if possible < 3 && complete == .yes then
    .check s!"Die vollständige Liste enthält höchstens {possible} verschiedene geeignete Vergleichswohnungen" false
  else missing comparisonsSource "Mindestens drei verschiedene benannte geeignete Wohnungen und ihre entsprechenden Entgelte"

inductive WrittenReason where
  | rentMirror (mirror : ApparentlyApplicableMirror)
  | database (extract : String) (qualifyingRentDatabaseAndExtract : Evidence)
  | expert (opinion expertName : String) (appointedAndSworn reasonedAndApplies : Evidence)
  | comparisons (rows : List ComparisonDwelling) (complete : Evidence)
  | other (namedReason : String) (legallySufficient : Evidence)
  deriving Repr

def WrittenReason.source : WrittenReason → String
  | .rentMirror _ => mirrorSource
  | .database .. => databaseSource
  | .expert .. => expertSource
  | .comparisons .. => comparisonsSource
  | .other .. => otherReasonSource

def WrittenReason.established (r : WrittenReason) (d : Demand) (availability : Option MirrorAvailability) : Guard :=
  match r with
  | .rentMirror mirror => mirror.usable d availability
  | .database extract qualifies => .all [
    .check "Die konkret in Bezug genommene Datenbankauskunft ist bezeichnet" !extract.isEmpty,
    premise databaseSource "Die bezeichnete Auskunft einer einschlägigen Mietdatenbank nach § 558e erklärt den Ansatz" qualifies]
  | .expert opinion expertName official reasoned => .all [
    .check "Das herangezogene Gutachten und sein Verfasser sind bezeichnet" (!opinion.isEmpty && !expertName.isEmpty),
    premise expertSource "Die konkrete Sachverständige ist öffentlich bestellt und vereidigt" official,
    premise expertSource "Das bezeichnete Gutachten enthält tragende Gründe für die verlangte Miete" reasoned]
  | .comparisons homes complete => comparableDwellings d homes complete
  | .other reason sufficient => .all [
    .check "Das weitere konkret verwendete Begründungsmittel ist bezeichnet" !reason.isEmpty,
    premise otherReasonSource "Das weitere Begründungsmittel genügt rechtlich für dieses Verlangen" sufficient]

inductive QualifiedMirrorAssessment where
  | relevant (assessment : AtDeclaration) (mirror apartmentEntries : String)
      (qualifiedUpdatedAndCoversUnit : Evidence) (entriesCommunicatedInNotice : Evidence)
  | noApplicable (assessment : AtDeclaration) (completeAbsenceOfRelevantQualifiedData : Evidence)
  | unknown | disputed
  deriving Repr

def QualifiedMirrorAssessment.applies (q : QualifiedMirrorAssessment) (d : Demand) : Guard :=
  match q with
  | .relevant review mirror rows applicable _ => .all [review.bound d qualifiedSource,
    if mirror.isEmpty || rows.isEmpty then missing qualifiedSource "Bezeichnung des qualifizierten Mietspiegels und seiner Wohnungsangaben"
    else .top,
    (match applicable with
     | .yes => premise qualifiedSource "Der qualifizierte und fortgeschriebene Mietspiegel enthält die bezeichneten Wohnungsangaben" .yes
     | .disputed => premise qualifiedSource "Relevante, fortgeschriebene qualifizierte Mietspiegeldaten sind streitig" .disputed
     | _ => missing qualifiedSource "Ob ein einschlägiger qualifizierter und fortgeschriebener Mietspiegel Angaben zu dieser Wohnung enthält")]
  | .noApplicable review absent => .all [review.bound d qualifiedSource,
    .deny (premise qualifiedSource "Das Fehlen einschlägiger qualifizierter und fortgeschriebener Mietspiegeldaten ist vollständig geprüft"
      (if absent == .no then .unknown else absent))]
  | .unknown => missing qualifiedSource "Einschlägige Angaben aus einem fortgeschriebenen qualifizierten Mietspiegel"
  | .disputed => premise qualifiedSource "Vorhandensein der einschlägigen qualifizierten Angaben ist streitig" .disputed

def QualifiedMirrorAssessment.satisfied (q : QualifiedMirrorAssessment) (d : Demand) : Guard :=
  let duty := q.applies d
  match q with
  | .relevant _ _ _ _ communicated =>
    if duty.established then .all [duty,
      premise qualifiedSource "Diese Angaben sind im konkret bezeichneten Erhöhungsverlangen mitgeteilt" communicated]
    else duty
  | .noApplicable .. => .deny duty
  | .unknown | .disputed => duty

structure NoticeFile where
  demand : Demand
  text : Form.DeclarationFacts
  reasons : List WrittenReason
  completeReasons : Evidence := .unknown
  availability : Option MirrorAvailability := none
  qualifiedMirror : QualifiedMirrorAssessment := .unknown
  deriving Repr

def NoticeFile.textForm (f : NoticeFile) (s : Scope) : Guard := .all [f.demand.identified s textSource,
  Form.textForm {declarations := .single f.text}]

def NoticeFile.mirrorDossier (f : NoticeFile) : Guard :=
  match f.availability with
  | some availability =>
    let activeMirror := f.reasons.any fun reason => match reason with
      | .rentMirror ⟨mirror,.current,.yes,_⟩ => !mirror.isEmpty
      | _ => false
    if (availability.noneAvailable f.demand).established &&
        (activeMirror || (f.qualifiedMirror.applies f.demand).established) then
      premise fallbackSource "Für denselben Abgabezeitpunkt werden vorhandene und fehlende einschlägige aktuelle Mietspiegel bezeugt" .disputed
    else .top
  | none => .top

def NoticeFile.reasonEvidence (f : NoticeFile) (reason : WrittenReason) : Guard :=
  let evidence := reason.established f.demand f.availability
  match reason with
  | .rentMirror _ => .all [f.mirrorDossier,evidence]
  | _ => evidence

def NoticeFile.reasoned (f : NoticeFile) (s : Scope) : Guard := .all [f.demand.identified s reasonsSource,
  .any ((f.reasons.map f.reasonEvidence) ++ [
    premise reasonsSource "Ein weiteres Begründungsmittel in diesem Erhöhungsverlangen bleibt möglich"
      (match f.completeReasons with | .yes => .no | .disputed => .disputed | _ => .unknown)])]

def NoticeFile.complies (f : NoticeFile) (s : Scope) : Guard := .all [
  f.textForm s, f.demand.withAmounts textSource (fun _ _ => .top),
  f.mirrorDossier, f.reasoned s, f.qualifiedMirror.satisfied f.demand]

def NoticeFile.findings (f : NoticeFile) (s : Scope) : List (Branch String) :=
  let demand := f.demand
  let start := demand.base.made.when?.bind Moment.tick?
  let referenceFindings := f.reasons.zipIdx.flatMap fun (reason, index) =>
    let used := issue s!"558a-reason-{index + 1}" [reason.source] demand.subject
      "Das bezeichnete Begründungsmittel trägt die formal geprüfte Begründung des Mietverlangens."
      (.all [demand.identified s reason.source,f.reasonEvidence reason]) start
    match reason with
    | .rentMirror mirror =>
      let applicable := Guard.all [demand.identified s mirrorSource,f.reasonEvidence reason]
      let range := match mirror.amounts with
        | .span .. => [issue s!"558a-reason-span-{index + 1}" [mirrorSource,spanSource] demand.subject
            "Die Forderung liegt einschließlich der Randwerte in der einschlägigen Mietspiegelspanne."
            applicable start]
        | _ => []
      let useAlternative := match mirror.track with
        | .current => []
        | _ => [issue s!"558a-reason-fallback-{index + 1}" [mirrorSource,fallbackSource] demand.subject
            "Für diese Erklärung trägt der andere Mietspiegel, weil bei Abgabe kein einschlägiger aktueller Mietspiegel vorhanden ist."
            applicable start]
      used :: range ++ useAlternative
    | _ => [used]
  [issue "558a-text-form" [textSource] demand.subject "Der Vermieter hat das konkrete Erhöhungsverlangen in Textform abgegeben."
      (f.textForm s) start,
   issue "558a-reasons" [reasonsSource] demand.subject "Eine formal ausreichende Begründung ist für dieses Erhöhungsverlangen belegt."
      (f.reasoned s) start,
   issue "558a-qualified-data-disclosure-required" [qualifiedSource] demand.subject
      "Für diese Wohnung müssen die qualifizierten Angaben auch bei Verwendung eines anderen Begründungsmittels mitgeteilt werden."
      (.all [demand.identified s qualifiedSource,f.qualifiedMirror.applies demand]) start,
   issue "558a-qualified-data-disclosure-complied" [qualifiedSource] demand.subject
      "Das Erhöhungsverlangen genügt der Prüfung der zusätzlichen Mitteilungspflicht aus § 558a Abs. 3."
      (.all [demand.identified s qualifiedSource,f.qualifiedMirror.satisfied demand]) start,
   issue "558a-demand-content-compliant" [textSource,reasonsSource,qualifiedSource] demand.subject
      "Form und Begründung des Erhöhungsverlangens erfüllen die beurteilten Voraussetzungen aus § 558a."
      (f.complies s) start,
   issue "558a-demand-received" [textSource] demand.subject
      "Der Zugang des genau bezeichneten Erhöhungsverlangens beim Mieter ist rechtlich belegt."
      (demand.accessGuard s textSource) (demand.claimedAccess.when?.bind Moment.tick?)] ++ referenceFindings

def adverseClause (clause : ProtectedRentClause) (s : Scope) : Branch String :=
  issue "558a-adverse-clause" [protectionSource] (clause.agreement.lease.subject ++ " · " ++ clause.agreement.id)
    "Die geprüfte zum Nachteil des Mieters von § 558a abweichende Abrede ist unwirksam."
    (clause.ineffectiveUnder s protectionSource) s.atTime.tick?

namespace Examples

def atDate (year : Year.Offset) (month : Month.Ordinal) (day : Day.Ordinal)
    (second : Fin 86400 := 0) : Moment := ⟨PlainDate.ofYearMonthDayClip year month day,second⟩

def instant (event : Moment) : Tick := event.tick?.getD 0

def key : LeaseRef := ⟨"Vertrag Rheinstrasse 18", "Wohnung L2", "Lotte", "Paul"⟩

def contract : LeaseObligationsAndRentReduction.LeaseContext :=
  ⟨key,⟨"Abschluss C18",instant (atDate 2025 1 11),.yes⟩,
    ⟨instant (atDate 2025 2 1),none,instant (atDate 2028 2 28),.yes⟩,
    instant (atDate 2028 2 28),.residential,.yes,.yes,.yes⟩

def scopeAt (reviewed : Moment) : Scope :=
  ⟨⟨contract,instant reviewed,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩⟩,reviewed,.expresslyExcluded⟩

def declared := atDate 2027 2 24 37600

def received := atDate 2027 3 31 54000

def document (identifier : String) (written delivered : Moment) : Demand :=
  { base := {
      lease := key
      id := identifier
      landlord := key.landlord
      tenant := key.tenant
      made := .occurred written
      concernsThisNonconsensualIncrease := .yes
      statutoryRoute := .comparativeRent558 }
    monthlyComponent := "Nettokaltmiete der Wohnung L2"
    formerMonthlyCents := .found 78000
    requestedMonthlyCents := .found 93000
    amountsReferToThisComponent := .yes
    claimedAccess := .occurred delivered
    access := some (.assessed ⟨identifier,key.tenant,⟨instant written,instant delivered,.yes,.yes⟩,.yes⟩) }

def durableText : Form.DeclarationFacts := {
  readable := .yes, declarantNamed := .yes, declarationOnMedium := .yes,
  personallyAddressed := .yes, sufficientlyAccessibleRetention := .yes, unchangedReproduction := .yes }

def baseDemand := document "Erhöhung Z18" declared received

def firstInspection : AtDeclaration := ⟨key,baseDemand.base.id,declared⟩

def span : ApparentlyApplicableMirror := ⟨"Geprüfter einfacher örtlicher Mietspiegel",.current,.yes,.span 91800 93000 .yes⟩

def adequateDatabase : WrittenReason := .database "Auszug Datenbank Q, Wohnung L2" .yes

def notice : NoticeFile := ⟨baseDemand,durableText,[.rentMirror span],.yes,none,.noApplicable firstInspection .yes⟩

def protective (id : String) : ProtectedRentClause :=
  ⟨⟨key,id,key.landlord,key.tenant,baseDemand.monthlyComponent,.occurred (atDate 2027 1 4),.yes⟩,.yes⟩

private def s := scopeAt (atDate 2027 4 2)
private def oldMirror : NoticeFile := {notice with
  reasons := [.rentMirror {span with track := .outdated}]
  availability := some ⟨firstInspection,.no⟩}
private def distantMirror : NoticeFile := {oldMirror with reasons := [.rentMirror {span with track := .comparableMunicipality}]}
private def tooHigh : NoticeFile := {notice with demand := {baseDemand with requestedMonthlyCents := .found 93001}}
private def declaredQualified : NoticeFile := {notice with
  reasons := [adequateDatabase]
  qualifiedMirror := .relevant firstInspection "Qualifizierter Mietspiegel R" "Wohnungstabelle Reihe L2" .yes .yes}
private def omittedQualified : NoticeFile := {declaredQualified with
  qualifiedMirror := .relevant firstInspection "Qualifizierter Mietspiegel R" "Wohnungstabelle Reihe L2" .yes .no}
private def incompleteQualified : NoticeFile := {declaredQualified with
  qualifiedMirror := .relevant firstInspection "Qualifizierter Mietspiegel R" "" .yes .yes}
private def inconsistentMirrors : NoticeFile := {oldMirror with reasons := .rentMirror span :: oldMirror.reasons}
private def threeHomes : List ComparisonDwelling := [⟨"Wohnung T3",.yes⟩,⟨"Wohnung U4",.yes⟩,⟨"Wohnung V5",.yes⟩]
private def correctHomes : NoticeFile := {notice with reasons := [.comparisons threeHomes .yes]}
private def duplicateHome : NoticeFile := {notice with reasons := [.comparisons [⟨"Wohnung T3",.yes⟩,⟨"Wohnung T3",.yes⟩,⟨"Wohnung U4",.yes⟩] .yes]}
private def conflictHomes : NoticeFile := {notice with reasons := [.comparisons (threeHomes ++ [⟨"Wohnung V5",.no⟩]) .yes]}
private def expert : NoticeFile := {notice with reasons := [.expert "Mietgutachten U, Akte Z18" "M. Reiners" .yes .yes]}
private def openBy (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem currentRangeIncludesBoundaryAndFallbackUsesDeclarationDate :
    (notice.complies s).established = true ∧
    (tooHigh.complies s).established false = true ∧
    (oldMirror.complies s).established = true ∧
    (distantMirror.complies s).established = true ∧
    (({oldMirror with availability := some ⟨firstInspection,.yes⟩} : NoticeFile).complies s).established false = true ∧
    openBy (({oldMirror with availability := some ⟨{firstInspection with measured := received},.no⟩} : NoticeFile).complies s) = true ∧
    openBy (({oldMirror with availability := none} : NoticeFile).complies s) = true := by decide

theorem reasonsAndQualifiedMirrorDisclosureAreDistinctRequirements :
    (declaredQualified.complies s).established = true ∧
    (omittedQualified.reasoned s).established = true ∧
    (omittedQualified.complies s).established false = true ∧
    (expert.complies s).established = true ∧
    (({expert with reasons := [.expert "Gutachten U" "M. Reiners" .no .yes]} : NoticeFile).complies s).established false = true ∧
    (({notice with reasons := [.other "Konkretes weiteres Begründungsmittel" .yes]} : NoticeFile).complies s).established = true ∧
    openBy (({notice with qualifiedMirror := .unknown} : NoticeFile).complies s) = true := by decide

theorem repeatedAndDisputedDwellingsDoNotSupplyAThirdComparableExample :
    (correctHomes.complies s).established = true ∧
    (duplicateHome.complies s).established false = true ∧
    openBy (conflictHomes.complies s) = true ∧
    (conflictHomes.complies s).gaps.any (·.evidence == .disputed) = true := by decide

theorem incompleteDisclosuresAndContradictoryAvailabilityRemainOpen :
    let unresolvedDuty : NoticeFile := {omittedQualified with
      qualifiedMirror := .relevant firstInspection "Qualifizierter Mietspiegel R" "Wohnungstabelle Reihe L2" .unknown .no}
    (incompleteQualified.reasoned s).established = true ∧
    openBy (incompleteQualified.complies s) = true ∧
    openBy (unresolvedDuty.complies s) = true ∧
    openBy (inconsistentMirrors.reasoned s) = true ∧
    openBy (inconsistentMirrors.complies s) = true ∧
    (inconsistentMirrors.complies s).gaps.any (·.evidence == .disputed) = true ∧
    openBy (({declaredQualified with demand := {baseDemand with requestedMonthlyCents := .unknown}} : NoticeFile).complies s) =
      true := by decide

theorem textFormAccessAndAdverseAgreementHaveSeparateEvidence :
    (notice.textForm s).established = true ∧
    (({notice with text := {durableText with sufficientlyAccessibleRetention := .no}} : NoticeFile).complies s).established false = true ∧
    (notice.demand.accessGuard s textSource).established = true ∧
    openBy (({notice.demand with access := some (.assessed ⟨"Andere Erklärung",key.tenant,
      ⟨instant declared,instant received,.yes,.yes⟩,.yes⟩)} : Demand).accessGuard s textSource) = true ∧
    (adverseClause (protective "Ausschluss der Begründung") s).supported = true ∧
    (adverseClause {protective "Abrede K2" with harmsTenantByDepartingFromThisProvision := .no} s).guard.established false = true := by decide

private def demo (id description : String) (f : NoticeFile) : PackageCase :=
  ⟨"RN-" ++ id,description,f.findings s,s.atTime.tick?,[],
    ["Die Befunde betreffen die Erklärung nach § 558a. Die materiell zulässige Vergleichsmiete und der beantragte Erhöhungsbetrag werden separat beurteilt."]⟩

def cases : List PackageCase := [
  demo "SPANNENGRENZE" "Der Vermieter übersendet ein dauerhaft speicherbares Mietverlangen über 930 EUR. Der aktuelle örtliche Mietspiegel weist 918 bis einschließlich 930 EUR aus." notice,
  demo "SPANNENGRENZE-UEBERSCHRITTEN" "Der Vermieter verlangt 930,01 EUR. Das liegt über der Höchstgrenze der verwendeten Spanne." tooHigh,
  demo "VERALTETER-MIETSPIEGEL" "Für die Abgabe am 24. Februar ist das Fehlen eines einschlägigen aktuellen Mietspiegels geprüft. Der Vermieter verwendet einen geeigneten älteren Mietspiegel." oldMirror,
  demo "VERGLEICHSGEMEINDE" "Für die Abgabe ohne einschlägigen aktuellen Mietspiegel verwendet der Vermieter einen rechtlich eingeordneten Mietspiegel einer vergleichbaren Gemeinde." distantMirror,
  demo "VERWENDBARKEIT-OFFEN" "Der Vermieter stützt das Verlangen auf einen älteren Mietspiegel. Ob am Abgabetag ein einschlägiger aktueller Mietspiegel verfügbar war, ist ungeklärt." {oldMirror with availability := none},
  demo "VERFUEGBARKEIT-STREITIG" "Der Vermieter verwendet einen veralteten und einen als einschlägig und aktuell eingestuften Mietspiegel. Der Aktenvermerk zur Abgabe bescheinigt zugleich, dass kein einschlägiger aktueller Mietspiegel vorhanden war." inconsistentMirrors,
  demo "DATENBANK-MIT-MIETSPIEGELANGABEN" "Die verwendete Mietdatenbank trägt die Begründung. Während der Vermieter sich darauf stützt, teilt er die im qualifizierten und fortgeschriebenen Mietspiegel vorhandenen Angaben mit." declaredQualified,
  demo "PFLICHTANGABEN-FEHLEN" "Dieselbe Mietdatenbank trägt die Begründung. Die ebenfalls einschlägigen Angaben im fortgeschriebenen qualifizierten Mietspiegel wurden weggelassen." omittedQualified,
  demo "PFLICHTANGABEN-NICHT-ZUGEORDNET" "Die Mietdatenbank trägt die Begründung. Ein einschlägiger fortgeschriebener qualifizierter Mietspiegel wird als vorhanden erfasst. Seine mitzuteilenden Wohnungsangaben sind in der Prüfakte noch nicht bezeichnet." incompleteQualified,
  demo "GUTACHTEN" "Eine öffentlich bestellte und vereidigte Sachverständige trägt ein für dieses Verlangen begründetes Gutachten bei." expert,
  demo "ANDERES-BEGRUENDUNGSMITTEL" "Die geprüfte Begründung benennt eine konkrete, rechtlich geeignete Wohnungs- und Mietpreisauswertung." {notice with reasons := [.other "Konkrete Wohnungs- und Mietpreisauswertung" .yes]},
  demo "DREI-WOHNUNGEN" "Drei rechtlich vergleichbare Wohnungen mit ihren einschlägigen Entgelten sind individuell benannt." correctHomes,
  demo "DOPPELTE-WOHNUNG" "Drei Zeilen nennen tatsächlich nur zwei verschiedene Wohnungen. Weitere Begründungsmittel sind nicht angegeben." duplicateHome,
  demo "VERGLEICHSBELEG-STREITIG" "Die Vergleichbarkeit der dritten eindeutig benannten Wohnung wird in derselben Akte sowohl bestätigt als auch verneint." conflictHomes,
  demo "FORMFEHLER" "Der Mieter kann den ausschließlich flüchtigen Text nicht für einen angemessenen Zeitraum speichern." {notice with text := {durableText with sufficientlyAccessibleRetention := .no}},
  ⟨"RN-BEGRUENDUNG-ABGEDUNGEN", "Die Mietabrede schließt zum spezifisch festgestellten Nachteil des Mieters die Pflicht aus § 558a aus.",
    [adverseClause (protective "Ausschluss der Begründung") s],s.atTime.tick?,[],[]⟩
]

end Examples

def package : Package := ⟨"comparative-rent-notice", "Form und Begründung der Vergleichsmietenerhöhung § 558a BGB", Examples.cases⟩

end GermanLegalLean.BGB.ComparativeRentNotice
