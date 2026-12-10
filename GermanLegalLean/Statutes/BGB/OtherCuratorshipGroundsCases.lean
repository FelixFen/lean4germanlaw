import GermanLegalLean.Statutes.BGB.OtherCuratorshipGrounds
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.BGB.OtherCuratorshipGroundsCases

open OtherCuratorshipGrounds
open PerformanceBreach (Occurrence)

private def event (id : String) (time : Tick) : Occurrence := ⟨id,time,.yes⟩

def context (id interest : String) (scope : Scope) (asOf : Tick := 500) : OtherCuratorshipGrounds.Context := ⟨⟨id,interest⟩,scope,asOf,.yes⟩
def review (c : OtherCuratorshipGrounds.Context) : SubjectReview := ⟨c.key,c.scope,c.assessedAt⟩
def need (c : OtherCuratorshipGrounds.Context) : Need := ⟨review c,.yes⟩

private def inspection : OtherCuratorshipGrounds.Context := context "Pflegschaft B9" "Berechtigtenposition im Urkundenverfahren" (.individualAffair "Abstimmung über die Altlastenabrechnung")
private def participant : UnknownParticipant := ⟨need inspection,.confirmedUnknown "Vorgeprüfte Urkundenakte B9" .yes⟩
private def heirContext : OtherCuratorshipGrounds.Context := context "Pflegschaft N5" "Anteil des nachrückenden Nacherben" (.individualAffair "Verwaltung der konkreten Anwartschaft im Verkauf F6")
private def successor : FutureSuccessor := ⟨need heirContext,"Nachlass Möller","Anteil des nachrückenden Nacherben",.notYetConceived .yes,.yes,.yes⟩
private def campaignContext : OtherCuratorshipGrounds.Context := context "Pflegschaft S8" "Zweckvermögen für das Hochwasserschutzprojekt" (.collectedAssets "Sammlungsvermögen S8")

private def assignment (who eventId : String) (power : FundPower) (fromTime untilTime : Tick) : EntrustedDuty :=
  ⟨review campaignContext,who,eventId,event (eventId ++ " gewährt") fromTime,power,.yes,
    .relinquished (event (eventId ++ " tatsächlich weggefallen") untilTime) .yes .unknown⟩

private def administer := assignment "Verein Flusshilfe" "Konkrete Verwaltungsberufung" .administration 100 260
private def spend := assignment "Dorfgemeinschaft" "Entscheidung über die Verwendung" .application 120 271
private def campaign : PublicCampaign := ⟨review campaignContext,"Öffentlicher Aufruf zum Einmalprojekt S8","Sammlungsvermögen S8",
  "Zeitlich begrenzte Hochwasserreparatur",event "Sammlung hat konkret Mittel zusammengebracht" 170,.yes,.yes,.yes,[administer,spend],.yes⟩

def absenceContext : OtherCuratorshipGrounds.Context := context "Abwesenheitspflegschaft A23" "Vermögen von Jana Kern" (.propertyAffair "Jana Kern" "Fällige Vermietungsangelegenheit S4")

def absence : AbsentPerson := ⟨need absenceContext,"Jana Kern",.found 18,.yes,.yes,.confirmedUnknown "Geprüfte Aufenthaltsakte A23" .yes⟩

def prevented : AbsentPerson := {absence with whereabouts := .known "Unterkunft in Bergen" .yes .yes .yes}

private def existingMandate : PriorSafeguard := ⟨review absenceContext,"Jana Kern","M. Linde","Auftrag zur Mietverwaltung L5",.mandate,
  event "Zugeordnete Erteilung L5" 220,event "Später festgestellte Gefährdung der Mietverwaltung" 465,.yes,.yes,.unknown⟩

private def who (c : OtherCuratorshipGrounds.Context) : String :=
  c.key.docket ++ " · " ++ c.key.interest ++ " · " ++ c.scope.subject

private def finding (c : OtherCuratorshipGrounds.Context) (ground : GroundEvidence) : Branch String :=
  let q := ground.evaluate c
  let answer := match q.basis,q.measure with
    | .futureSuccessor,.discretionary => "Für genau diese Nacherbenposition kann bis zum Eintritt der Nacherbfolge ein Pfleger bestellt werden."
    | _,.discretionary => "Ein Pfleger kann im individuell abgegrenzten Gegenstand bestellt werden."
    | _,.required => "In der konkret fürsorgebedürftigen Vermögensangelegenheit ist ein Abwesenheitspfleger zu bestellen."
  let id := match q.basis with
    | .uncertainParticipant => "1882-unknown-party-may-be-represented"
    | .futureSuccessor => "1882-future-remainderman-may-be-represented-with-limited-duration"
    | .collectedProperty => "1883-curator-for-precise-fund-may-be-appointed"
    | .absentee .unknownWhereabouts => "1884-absentee-curatorship-required-if-whereabouts-are-unknown"
    | .absentee .cannotReturnAndManage => "1884-absentee-curatorship-required-if-both-impediments-hold"
    | .despitePriorSafeguard _ => "1884-prior-safeguard-does-not-bar-this-required-curatorship"
  ⟨id,[q.basis.source],who c,answer,q.conditions,if q.supports then some c.assessedAt else none⟩

private def description (id caption : String) (c : OtherCuratorshipGrounds.Context) (grounds : List GroundEvidence) : PackageCase :=
  ⟨id,caption,grounds.map (finding c),some c.assessedAt,[],[
    "Prüfung der gesetzlichen Grundlage im genau bezeichneten Gegenstand. Gerichtliche Auswahl, Bestellung und Vollzug werden in der jeweiligen Bestellungsakte gesondert geprüft."]⟩

set_option maxRecDepth 16500
set_option maxHeartbeats 1150000

theorem unknown_or_uncertain_status_opens_discretion_and_does_not_arise_from_missing_data :
    let p := GroundEvidence.participant participant
    (p.evaluate inspection).supports = true ∧
    (p.evaluate inspection).measure = .discretionary ∧
    ({participant with status := .confirmedUncertain "Nachgewiesener Bestimmungsstreit B9" .yes}.eligible inspection).established = true ∧
    ({participant with status := .established "Sicher bestimmter Beteiligter" .yes}.eligible inspection).established false = true ∧
    ({participant with status := .unresolved}.eligible inspection).established false = false ∧
    ({participant with need.necessaryCareForExactlyThisInterest := .no}.eligible inspection).established false = true := by decide +kernel

theorem future_remainderman_route_needs_the_exact_position_and_still_pending_event :
    (successor.eligible heirContext).established = true ∧
    ({successor with futureIdentity := .namesLater "Personenbestimmung im künftigen Eintrittsfall" .yes}.eligible heirContext).established = true ∧
    ({successor with subsequentInheritanceStillPending := .no}.eligible heirContext).established false = true ∧
    ({successor with remaindermanPosition := "Andere Nacherbschaft"}.eligible heirContext).established false = true := by decide +kernel

theorem gathered_assets_require_publicity_a_temporary_purpose_and_loss_of_concrete_responsibilities :
    (campaign.eligible campaignContext).established = true ∧
    ({campaign with actuallyPublicCollection := .no}.eligible campaignContext).established false = true ∧
    ({campaign with purposeIsTemporary := .no}.eligible campaignContext).established false = true ∧
    ({campaign with delegations := [administer,{spend with status := .continues .yes}]}.eligible campaignContext).established false = true ∧
    ({campaign with delegations := [administer,{spend with status := .unknown}]}.eligible campaignContext).established false = false := by decide +kernel

theorem qualifying_adult_absence_for_property_is_required_and_cannot_be_inferred_from_uncertainty :
    let positive := (GroundEvidence.absent absence .unknownWhereabouts).evaluate absenceContext
    positive.supports = true ∧ positive.measure = .required ∧
    ({absence with completedYears := .found 17}.qualifies absenceContext .unknownWhereabouts).established false = true ∧
    ({absence with whereabouts := .unresolved}.qualifies absenceContext .unknownWhereabouts).established false = false ∧
    ({absence with need.necessaryCareForExactlyThisInterest := .no}.qualifies absenceContext .unknownWhereabouts).established false = true := by decide +kernel

theorem both_real_impediments_are_needed_when_location_is_known :
    (prevented.qualifies absenceContext .cannotReturnAndManage).established = true ∧
    ({prevented with whereabouts := .known "Bergen" .yes .yes .no}.qualifies absenceContext .cannotReturnAndManage).established false = true ∧
    ({prevented with whereabouts := .known "Bergen" .yes .unknown .yes}.qualifies absenceContext .cannotReturnAndManage).established false = false ∧
    (prevented.qualifies absenceContext .unknownWhereabouts).established false = true := by decide +kernel

theorem the_pre_existing_mandate_or_power_and_exact_reason_for_revocation_are_jointly_required :
    ((GroundEvidence.precaution absence .unknownWhereabouts existingMandate).conditions absenceContext).established = true ∧
    ((GroundEvidence.precaution prevented .cannotReturnAndManage {existingMandate with kind := .powerOfAttorney}).conditions absenceContext).established = true ∧
    ({existingMandate with theseChangedCircumstancesJustifyRevokingThisInstrument := .no}.revocationGround absenceContext absence).established false = true ∧
    ({existingMandate with fromAbsentee := "Fremde Person"}.revocationGround absenceContext absence).established false = true := by decide +kernel

def package : Package := ⟨"other-curatorship-grounds","Anordnungsgründe sonstiger Pflegschaften",[
  description "V1882-unbekannt" "Die konkrete Beteiligtenstellung ist nach geprüfter Akte unbekannt. Die genau beschriebene Angelegenheit benötigt Fürsorge." inspection [.participant participant],
  description "V1882-ungewiss" "Zwei rechtlich in Betracht kommende Beteiligtenrollen sind noch nicht eindeutig bestimmt." inspection [.participant {participant with status := .confirmedUncertain "Nachgewiesener Bestimmungsstreit B9" .yes}],
  description "V1882-beteiligter-bestimmt" "Der zuvor gesuchte Beteiligte ist für diese konkrete Angelegenheit bereits eindeutig bestimmt." inspection [.participant {participant with status := .established "Sicher bestimmter Beteiligter" .yes}],
  description "V1882-akte-offen" "Für die konkrete Beteiligtenstellung ist die Akte nicht vollständig. Unbekanntheit steht noch nicht rechtlich fest." inspection [.participant {participant with status := .unresolved}],
  description "V1882-fuersorge-ausgeschlossen" "Die unbekannte Rolle ist nachgewiesen. Die konkrete Angelegenheit erfordert ausdrücklich keine Fürsorge." inspection [.participant {participant with need.necessaryCareForExactlyThisInterest := .no}],
  description "V1882-nacherbe-nicht-gezeugt" "Der zugeordnete Nacherbe ist noch nicht gezeugt. Nacherbfolge und Bedarf sind in der betroffenen Angelegenheit getrennt belegt." heirContext [.future successor],
  description "V1882-nacherbe-kuenftiges-ereignis" "Die Person soll durch das konkret bestimmte künftige Ereignis feststehen. Die Nacherbfolge ist noch nicht eingetreten." heirContext [.future {successor with futureIdentity := .namesLater "Personenbestimmung im künftigen Eintrittsfall" .yes}],
  description "V1882-nacherbfolge-schon-eingetreten" "Die Akte bestätigt den bereits erfolgten Eintritt der konkret beurteilten Nacherbfolge." heirContext [.future {successor with subsequentInheritanceStillPending := .no}],
  description "V1883-oeffentliches-einmalprojekt" "Die öffentliche Einmalsammlung ist erfolgt. Beide belegten Zuständigkeitspositionen sind weggefallen und keine rechtlich fortbestehende Nachbesetzung existiert." campaignContext [.collected campaign],
  description "V1883-private-sammlung" "Die Mittel stammen ausschließlich aus einer konkret festgestellten privaten Sammlung." campaignContext [.collected {campaign with actuallyPublicCollection := .no}],
  description "V1883-dauerzweck" "Der Zweck der öffentlichen Sammlung ist ausdrücklich auf Dauer angelegt." campaignContext [.collected {campaign with purposeIsTemporary := .no}],
  description "V1883-jemand-weiter-berufen" "Eine konkret für die Verwendung berufene Stelle ist weiterhin zuständig." campaignContext [.collected {campaign with delegations := [administer,{spend with status := .continues .yes}]}],
  description "V1883-zustaendigkeit-offen" "Ob die Verantwortung der zweiten konkret berufenen Stelle weggefallen ist, bleibt offen." campaignContext [.collected {campaign with delegations := [administer,{spend with status := .unknown}]}],
  description "V1884-unbekannter-aufenthalt-volljaehrig" "Bei der belegt abwesenden 18-jährigen Person ist der Aufenthalt nach geprüfter Akte unbekannt. Es besteht eine zugeordnete Vermögensangelegenheit." absenceContext [.absent absence .unknownWhereabouts],
  description "V1884-siebzehn" "Die konkret abwesende Person ist 17 Jahre alt. Diese Abwesenheitspflegschaft setzt Volljährigkeit voraus." absenceContext [.absent {absence with completedYears := .found 17} .unknownWhereabouts],
  description "V1884-aufenthaltsakte-offen" "Die Unterlagen bestimmen nicht, ob der Aufenthalt bekannt oder unbekannt ist." absenceContext [.absent {absence with whereabouts := .unresolved} .unknownWhereabouts],
  description "V1884-keine-fuersorge-erforderlich" "Die abwesende volljährige Person hat einen unbekannten Aufenthaltsort. Für diese Vermögensangelegenheit besteht kein Fürsorgebedarf." absenceContext [.absent {absence with need.necessaryCareForExactlyThisInterest := .no} .unknownWhereabouts],
  description "V1884-bekannt-beide-hindernisse" "Der konkrete Aufenthaltsort ist bekannt. Die Rückkehr sowie die Besorgung der genauen Vermögensangelegenheit sind verhindert." absenceContext [.absent prevented .cannotReturnAndManage],
  description "V1884-bekannt-nur-rueckkehr-verhindert" "Rückkehr ist verhindert. Die Person kann ihre Vermögensangelegenheit aber nachweislich selbst besorgen." absenceContext [.absent {prevented with whereabouts := .known "Bergen" .yes .yes .no} .cannotReturnAndManage],
  description "V1884-bekannt-rueckkehr-offen" "Der benannte Aufenthaltsort und die Verhinderung der Vermögensbesorgung stehen fest. Unklar bleibt, ob die Rückkehr verhindert ist." absenceContext [.absent {prevented with whereabouts := .known "Bergen" .yes .unknown .yes} .cannotReturnAndManage],
  description "V1884-auftrag-mit-widerrufsanlass" "Der frühere Auftrag und nachträgliche zum Widerruf Anlass gebende Umstände sind belegt. Eine tatsächliche Widerrufserklärung wird nicht vorausgesetzt." absenceContext
    [.absent absence .unknownWhereabouts,.precaution absence .unknownWhereabouts existingMandate],
  description "V1884-vollmacht-mit-widerrufsanlass" "Bei bekannter Abwesenheit mit beiden Hindernissen besteht eine konkret erteilte Vollmacht und ein nachträglicher Widerrufsanlass." absenceContext
    [.absent prevented .cannotReturnAndManage,.precaution prevented .cannotReturnAndManage {existingMandate with kind := .powerOfAttorney}],
  description "V1884-kein-widerrufsanlass" "Der Auftrag ist belegt. Die vorgelegte Veränderung gibt nach der konkret eingegebenen Rechtsbeurteilung keinen Anlass zum Widerruf." absenceContext
    [.precaution absence .unknownWhereabouts {existingMandate with theseChangedCircumstancesJustifyRevokingThisInstrument := .no}]
]⟩

end GermanLegalLean.BGB.OtherCuratorshipGroundsCases
