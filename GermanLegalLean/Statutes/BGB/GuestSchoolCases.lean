import GermanLegalLean.Statutes.BGB.GuestSchoolCloseout
import GermanLegalLean.Statutes.BGB.PackageTravelCureCases

namespace GermanLegalLean.BGB.GuestSchoolCases

open GuestSchoolStay
open GuestSchoolCloseout
open PackageTravelContractCases (rider tick event limits openIssue)
open PackageTravelUnilateralChangesCases (booking expedition delivery day schedule)
open PackageTravelDefectsCases (hotelDue)
open PackageTravelCureCases (problem ordinaryRequest fixedPeriod)
open PackageTravelTermination (Termination)
open PackageTravelRescission (AgreedFlatRate IndividualCompensation)

private def original : GuestSchoolStay.Case :=
  ⟨expedition,rider,limits,"Gastschülerin S4",.yes,"Deutschland","Lettland",.yes,.yes,.school (.found 3) .yes,.no,.yes⟩
private def short : GuestSchoolStay.Case := {original with activity := .school (.found 2) .yes}
private def agreedShort := {short with applicationAgreedForShortOrInternship := .yes}
private def internship := {original with activity := .internship .yes, applicationAgreedForShortOrInternship := .yes}
private def cooperation : Cooperation := ⟨rider.id,original.pupil,.yes,.yes⟩
private def arrivalPhase : PerformancePhase :=
  ⟨rider.id,original.pupil,.found (tick hotelDue),.found (tick (hotelDue + 3600)),.yes⟩
private def schoolPhase : PerformancePhase :=
  ⟨rider.id,original.pupil,.found (tick (36 * day)),.found (tick (40 * day)),.yes⟩
private def housing : HostFamilyPerformance :=
  ⟨rider.id,original.pupil,"Gastfamilie G7",event "Tatsächliche Aufnahme G7" hotelDue,.yes,.yes,.yes,arrivalPhase⟩
private def education : SchoolPerformance :=
  ⟨rider.id,original.pupil,"Schule S8",event "Aufnahme in den Schulbetrieb ist organisiert" (30 * day),.yes,schoolPhase⟩
private def timeline : StayTimeline :=
  ⟨rider.id,.found (tick (35 * day)),.unfinishedThrough expedition.asOf .yes,.found (tick (21 * day)),.yes,
    .found (some (event "Gastschulreise tatsächlich angetreten" (35 * day)))⟩

private def withdrawal : GuestSchoolCloseout.ExitNotice :=
  ⟨delivery "Rücktritt vom Gastschulvertrag R4" rider.traveller rider.organiser (30 * day) (30 * day + 8),
    .yes,.no,.unknown,.unknown,.unknown⟩
private def earlyActualDeparture : StayTimeline := {
  timeline with actualDeparture := .found (some (event "Reise ist schon vorzeitig angetreten" (29 * day))) }
private def actualDepartureAtWithdrawal : StayTimeline := {
  timeline with actualDeparture := .found (some (event "Tatsächlicher Antritt bei Zugang des Rücktritts" (30 * day + 8))) }
private def preparation : Preparation := ⟨rider.id,original.pupil,event "Vorbereitungsseminar" (19 * day),.yes,.unknown⟩
private def schoolAdvice : AdvanceInformation :=
  ⟨delivery "Reiseinformationen zu F14 und A60" rider.organiser rider.traveller (21 * day - 12) (21 * day),
    original.pupil,⟨"Gastfamilie G7","Familie M.","Anschrift der Gastfamilie",.yes⟩,
    ⟨"Anlaufstelle A60","Ansprechperson B.","Erreichbarer Kontakt im Modellfall","Lettland",.yes⟩,.unknown⟩
private def fullyPrepared : CompensationConditions := ⟨preparation,schoolAdvice,.no⟩
private def afterDeadline : AdvanceInformation := {schoolAdvice with
  communication := delivery "Adressinformation nach der Ausschlusszeit" rider.organiser rider.traveller (21 * day) (21 * day + 1)}
private def sinceBeforeContract : AdvanceInformation := {schoolAdvice with
  communication := delivery "Zugeordnete Information bei Anbahnung des Vertrags" rider.organiser rider.traveller 90 100}
private def afterWithdrawal : Preparation := {preparation with performed := event "Vorbereitung erst nach Rücktritt" (31 * day)}
private def settlement : IndividualCompensation :=
  ⟨rider.id,withdrawal.declaration.issued.name,.yes,.found 12000,.found 6000,.yes⟩
private def flat : AgreedFlatRate :=
  ⟨rider.id,withdrawal.declaration.issued.name,"Einbezogene Stufe P7",.found 27000,.yes,.yes,.yes,.yes,.yes⟩
private def ordinaryWithdrawal : PackageTravelRescission.ExitNotice := ⟨withdrawal.declaration,.yes,.unknown⟩
private def reasonRequest : ExplanationRequest := {
  withdrawal := withdrawal.declaration.issued.name,
  demand := delivery "Bezifferte Entschädigungsforderung F25" rider.organiser rider.traveller (32 * day) (32 * day + 10),
  request := delivery "Begründungsverlangen R26" rider.traveller rider.organiser (32 * day + 20) (32 * day + 30),
  concernsTheClaimedAmount := .yes, amountDemanded := .found 27000 }

private def terminationMoment := tick (hotelDue + 2700)
private def declaredTermination : GuestSchoolCloseout.ExitNotice :=
  ⟨delivery "Kündigung des Gastschulvertrags A33" rider.traveller rider.organiser (hotelDue + 2690) (hotelDue + 2700),
   .no,.yes,.unknown,.unknown,.unknown⟩
private def noPriority : Section651lFinding := ⟨rider.id,expedition.id,rider.traveller,rider.organiser,.found terminationMoment,.no⟩
private def ordinaryTerms : Termination :=
  ⟨problem,.expired ordinaryRequest fixedPeriod,⟨rider.id,problem.id,terminationMoment,.yes⟩,
    ⟨declaredTermination.declaration,.unknown⟩,.yes,.no,.unknown⟩
private def winding : WindingUp := ⟨declaredTermination,.otherwiseAssessed noPriority⟩
private def ordinaryCanBeUsed : WindingUp := ⟨declaredTermination,.checkedRule booking ordinaryTerms⟩
private def closedAtReceipt : StayTimeline := {timeline with completion := .ended (event "Reiseende" (hotelDue + 2700))}
private def startsAtReceipt : StayTimeline := {
  timeline with
  actualDeparture := .found (some (event "Reiseantritt bei gleicher Zeitmarke wie Zugang" (hotelDue + 2700))) }
private def earlyExit : GuestSchoolCloseout.ExitNotice := {declaredTermination with
  declaration := delivery "Vor Reisebeginn erklärte Kündigung" rider.traveller rider.organiser (32 * day) (32 * day + 10)}
private def beforeDeparture : WindingUp := ⟨earlyExit,.otherwiseAssessed {noPriority with evaluatedAt := .found (tick (32 * day + 10))}⟩
private def balance : PriceAccount :=
  ⟨rider.id,declaredTermination.declaration.issued.name,.found 26000,.yes⟩
private def measure : NecessaryMeasure := ⟨rider.id,declaredTermination.declaration.issued.name,"Beherbergung nach Auflösung",.yes⟩
private def transport : TransportMeasure := ⟨{measure with measure := "Rückbeförderung"},original.pupil,.yes⟩
private def extra : ExtraCost :=
  ⟨rider.id,declaredTermination.declaration.issued.name,"Tatsächlich entstandene Zusatzkosten",.found 3900,.yes⟩

set_option maxRecDepth 18000
set_option maxHeartbeats 50000000

theorem three_months_and_regular_schooling_trigger_the_enumerated_corresponding_rules :
    original.longSchool.established ∧
    (original.corresponds (.section651a 5)).established ∧
    (original.corresponds (.section651a 3)).established false ∧
    (original.corresponds .section651b).established ∧ (original.corresponds .section651c).established false ∧
    (original.corresponds (.section651d 4)).established ∧ (original.corresponds (.section651d 5)).established false ∧
    (original.corresponds (.section651eThrough651t .preDepartureWithdrawal)).established ∧
    (original.corresponds (.section651eThrough651t .seriousDefectTermination)).established ∧
    (original.corresponds (.section651eThrough651t .returnAndPrepayment)).established ∧
    ({original with hostState := original.homeState}.applies).established false :=
  by decide +kernel

theorem shorter_school_and_internship_need_an_affirmative_agreement :
    short.applies.established false ∧ agreedShort.agreedShorterOrInternship.established ∧
    internship.agreedShorterOrInternship.established ∧
    ({internship with applicationAgreedForShortOrInternship := .no}.applies).established false ∧
    openIssue ({short with applicationAgreedForShortOrInternship := .unknown}.applies) ∧
    ({original with activity := .school (.found 6) .no}.applies).established false ∧
    openIssue ({original with activity := .school .unknown .yes,applicationAgreedForShortOrInternship := .yes}.longSchool) :=
  by decide +kernel

theorem cooperation_and_performance_are_independent_for_family_and_learning :
    (cooperation.homeOwed original).established ∧
    (cooperation.schoolOwed original).established ∧
    (housing.satisfies cooperation original).established ∧
    (education.satisfies cooperation original).established ∧
    ({education with school := "Geregelter Praktikumsbetrieb"}.satisfies cooperation internship).established ∧
    ({housing with actuallyPlaced := event "Aufnahme vor Vertragsabschluss" 75}.satisfies cooperation original).established false ∧
    ({education with arrangementsMade := event "Schulplatz erst nach dem Schulabschnitt" (41 * day)}.satisfies cooperation original).established false ∧
    openIssue ({education with phase.begins := .unknown}.satisfies cooperation original) ∧
    ({housing with careAppropriateUnderLocalConditions := .no}.satisfies cooperation original).established false ∧
    ({cooperation with cooperationForHostFamily := .no}.homeOwed original).established false ∧
    ({cooperation with cooperationForHostFamily := .no}.schoolOwed original).established ∧
    openIssue ({cooperation with cooperationForRegularAttendance := .unknown}.schoolOwed original) :=
  by decide +kernel

theorem predeparture_compensation_requires_both_contacts_and_preparation_by_the_relevant_dates :
    (fullyPrepared.referredCompensation withdrawal original timeline).established ∧
    (fullyPrepared.compensationMayBeDemanded withdrawal original timeline).established ∧
    ({fullyPrepared with exceptionalCircumstancesExcludeUnderSection651h := .yes}.compensationMayBeDemanded
      withdrawal original timeline).established false ∧
    ({fullyPrepared with advice.family.familyAssignedForArrivalOfThisPupil := .no}.referredCompensation
      withdrawal original timeline).established false ∧
    ({fullyPrepared with advice.localContact.actuallyReachableAndCanTakeRequestsForRemedy := .no}.referredCompensation
      withdrawal original timeline).established false ∧
    ({fullyPrepared with advice := afterDeadline}.referredCompensation withdrawal original timeline).established false ∧
    ({fullyPrepared with preparation := afterWithdrawal}.referredCompensation withdrawal original timeline).established false ∧
    ({fullyPrepared with advice := sinceBeforeContract}.referredCompensation withdrawal original timeline).established ∧
    (fullyPrepared.referredCompensation withdrawal original earlyActualDeparture).established false ∧
    (fullyPrepared.referredCompensation withdrawal original {timeline with actualDeparture := .found none}).established ∧
    openIssue (fullyPrepared.referredCompensation withdrawal original {timeline with actualDeparture := .unknown}) ∧
    openIssue (fullyPrepared.referredCompensation withdrawal original actualDepartureAtWithdrawal) ∧
    (fullyPrepared.referredCompensation {withdrawal with receivedBeforeDepartureAtSharedMark := .yes}
      original actualDepartureAtWithdrawal).established ∧
    (fullyPrepared.referredCompensation {withdrawal with receivedAfterDepartureAtSharedMark := .yes}
      original actualDepartureAtWithdrawal).established false ∧
    openIssue (fullyPrepared.referredCompensation
      {withdrawal with receivedAfterDepartureAtSharedMark := .yes,receivedBeforeDepartureAtSharedMark := .yes}
      original actualDepartureAtWithdrawal) ∧
    openIssue (fullyPrepared.referredCompensation withdrawal original {timeline with latestInformation := .unknown}) :=
  by decide +kernel

theorem section_651h_amount_and_reasoning_follow_the_separately_confirmed_school_conditions :
    ((CompensationMethod.individual settlement).calculated fullyPrepared withdrawal original timeline).2 = some 40000 ∧
    (PackageTravelRescission.CompensationMethod.individual settlement).amountCents ordinaryWithdrawal
      (.absent .yes) booking schedule expedition = some 40000 ∧
    ((CompensationMethod.flat flat).calculated fullyPrepared withdrawal original timeline).2 = some 27000 ∧
    ((CompensationMethod.individual settlement).calculated {fullyPrepared with advice := afterDeadline}
      withdrawal original timeline).2 = none ∧
    (reasonRequest.reasoningOwed fullyPrepared withdrawal original timeline).established ∧
    (reasonRequest.reasoningOwed {fullyPrepared with exceptionalCircumstancesExcludeUnderSection651h := .yes}
      withdrawal original timeline).established ∧
    openIssue ({reasonRequest with amountDemanded := .unknown}.reasoningOwed fullyPrepared withdrawal original timeline) ∧
    ({reasonRequest with concernsTheClaimedAmount := .no}.reasoningOwed fullyPrepared withdrawal original timeline).established false :=
  by decide +kernel

theorem availability_of_section_651l_displaces_special_termination_without_a_second_declaration :
    (winding.specialCloseout original timeline).established ∧
    (winding.displaced original timeline).established false ∧
    (ordinaryCanBeUsed.displaced original timeline).established ∧
    (ordinaryTerms.operative booking expedition).established false ∧
    (ordinaryCanBeUsed.specialCloseout original timeline).established false ∧
    openIssue ({winding with priority := .unknown}.specialCloseout original timeline) ∧
    (beforeDeparture.specialCloseout original timeline).established false ∧
    openIssue (winding.specialCloseout original {timeline with actualDeparture := .unknown}) ∧
    openIssue (winding.specialCloseout original startsAtReceipt) ∧
    ({winding with exit.receivedAfterDepartureAtSharedMark := .yes}.specialCloseout original startsAtReceipt).established ∧
    openIssue (winding.specialCloseout original closedAtReceipt) ∧
    ({winding with exit.receivedBeforeCompletionAtSharedMark := .yes}.specialCloseout original closedAtReceipt).established :=
  by decide +kernel

theorem special_closeout_allocates_saved_costs_return_transport_and_extra_costs :
    (balance.balance winding original timeline).2 = some 32000 ∧
    ({balance with costsSaved := .found 60000}.balance winding original timeline).2 = some 0 ∧
    openIssue ({balance with costsSaved := .unknown}.balance winding original timeline).1 ∧
    (measure.owed winding original timeline).established ∧ (transport.owed winding original timeline).established ∧
    ({transport with contractIncludesTransportOfThisPupil := .no}.owed winding original timeline).established false ∧
    ({transport with necessary.necessaryBecauseOfThisTermination := .no}.owed winding original timeline).established false ∧
    (extra.travellerBears winding original timeline).established ∧
    (balance.balance ordinaryCanBeUsed original timeline).2.isNone ∧
    (measure.owed ordinaryCanBeUsed original timeline).established false ∧
    (transport.owed ordinaryCanBeUsed original timeline).established false ∧
    (extra.travellerBears ordinaryCanBeUsed original timeline).established false :=
  by decide +kernel

private def found (c : GuestSchoolStay.Case) (id source text : String) (g : Guard) (cents : Option Nat := none) : Branch String :=
  ⟨id,[source],c.contract.id,text ++ (cents.map (fun amount => s!" Bezifferter Betrag {amount} Cent.")).getD "",g,none⟩

private def scopeCase (id description : String) (c : GuestSchoolStay.Case) : PackageCase :=
  ⟨"651u-" ++ id,description,[
    found c "long-school-stay" longSource "Der Aufenthalt fällt wegen geregelten Schulbesuchs und der bestimmten Dauer unmittelbar in § 651u Abs. 1 Satz 1."
      c.longSchool,
    found c "shorter-school-or-internship-under-agreement" otherSource "Ein kürzerer Schulaufenthalt oder ein geregeltes Praktikum ist wegen einer entsprechenden Vereinbarung erfasst."
      c.agreedShorterOrInternship,
    found c "predeparture-rules-referred" longSource "§ 651h ist auf den erfassten Gastschulvertrag entsprechend anzuwenden." (c.corresponds (.section651eThrough651t .preDepartureWithdrawal)),
    found c "termination-rules-referred" longSource "§ 651l ist auf den erfassten Gastschulvertrag entsprechend anzuwenden." (c.corresponds (.section651eThrough651t .seriousDefectTermination)),
    found c "linked-online-rule-referred" longSource "§ 651c gehört zum ausgestalteten Verweis des § 651u." (c.corresponds .section651c)
  ],some c.trip.asOf,[],[]⟩

private def performCase (id description : String) (c : GuestSchoolStay.Case) (p : Cooperation)
    (f : HostFamilyPerformance) (education : SchoolPerformance) : PackageCase :=
  ⟨"651u-" ++ id,description,[
    found c "organiser-duties-with-cooperation" dutySource "Für die konkret mitwirkende Tätigkeit trägt der Veranstalter die gesetzlich bezeichnete Pflicht."
      (.any [p.homeOwed c,p.schoolOwed c]),
    found c "housing-supervision-care-owed" homeSource "Angemessene Unterkunft, Beaufsichtigung und Betreuung in der Gastfamilie sind zu verschaffen."
      (p.homeOwed c),
    found c "housing-supervision-care-performed" homeSource "Unterkunft, Beaufsichtigung und Betreuung sind im Einzelfall angemessen bereitgestellt."
      (f.satisfies p c),
    found c "regular-attendance-owed" schoolSource "Der Veranstalter muss die Voraussetzungen für die geregelte Tätigkeit im Aufnahmeland schaffen."
      (p.schoolOwed c),
    found c "regular-attendance-enabled" schoolSource "Die Voraussetzungen für die geprüfte geregelte Tätigkeit sind hergestellt."
      (education.satisfies p c)
  ],some c.trip.asOf,[],[]⟩

private def compensationCase (id description : String) (x : CompensationConditions) (s : StayTimeline)
    (m : CompensationMethod) : PackageCase :=
  let (calculated,amount) := m.calculated x withdrawal original s
  let family := withdrawal.withdrawal original s fun when => .all [x.advice.timing original s withdrawal when,x.advice.family.complete]
  let localContact := withdrawal.withdrawal original s fun when => .all [
    x.advice.timing original s withdrawal when,x.advice.localContact.complete original]
  ⟨"651u-" ++ id,description,[
    found original "host-family-information" familySource "Reisender kennt die Anschrift und den Namen der für die Ankunft vorgesehenen Familie rechtzeitig." family,
    found original "local-contact-for-remedy" localSource "Der erreichbare Ansprechpartner im Aufnahmeland für Abhilfeverlangen ist rechtzeitig bestimmt und mitgeteilt." localContact,
    found original "section-651h-compensation-available" compensationSource "Die besonderen Anschlussbedingungen für die Entschädigung nach § 651h sind erfüllt."
      (x.compensationMayBeDemanded withdrawal original s),
    found original "section-651h-amount-determined" compensationSource "Die konkrete Entschädigung ist nach den einschlägigen Bedingungen berechnet."
      calculated amount,
    found original "reason-for-demanded-amount-owed" compensationSource "Die bezifferte Entschädigungsforderung muss auf das konkrete Verlangen begründet werden."
      (reasonRequest.reasoningOwed x withdrawal original s)
  ],some original.trip.asOf,[],[]⟩

private def windingCase (id description : String) (w : WindingUp) (s : StayTimeline) (p : PriceAccount) : PackageCase :=
  let (settled,amount) := p.balance w original s
  ⟨"651u-" ++ id,description,[
    found original "special-termination-operative" terminationSource "Die Kündigung des Gastschulvertrags trägt die besonderen Regeln vor Reiseende."
      (w.specialCloseout original s),
    found original "section-651l-displaces-special-closeout" displacementSource "Ein einschlägiges Kündigungsrecht nach § 651l verdrängt im konkreten Fall die besonderen Folgen der ersten vier Sätze."
      (w.displaced original s),
    found original "price-less-saved-costs" balanceSource "Der Veranstalter kann die rechtlich bestimmte Differenz zwischen vereinbartem Reisepreis und ersparten Aufwendungen verlangen."
      settled amount,
    found original "necessary-measures-by-organiser" measuresSource "Der Veranstalter trägt die Pflicht, die durch diese Kündigung erforderlichen Maßnahmen zu treffen."
      (measure.owed w original s),
    found original "included-return-transport" measuresSource "Bei vereinbarter Beförderung ist die Rückbeförderung des Gastschülers zu veranlassen."
      (transport.owed w original s),
    found original "necessary-extra-cost-for-traveller" extraSource "Der Reisende trägt die konkret zugeordneten Mehrkosten der besonderen Abwicklung."
      (extra.travellerBears w original s)
  ],some original.trip.asOf,[],[]⟩

def package : Package := ⟨"guest-school-stays","Gastschulaufenthalt, Vorinformation und Abwicklung nach § 651u BGB",[
  scopeCase "THREE-MONTHS" "Die Gastschülerin soll genau drei rechtlich bestimmte Kalendermonate bei einer Gastfamilie in einem anderen Staat die Schule geregelt besuchen."
    original,
  scopeCase "TWO-MONTHS-NO-AGREEMENT" "Die Reise umfasst einen kürzeren Schulaufenthalt. Eine entsprechende Vereinbarung fehlt nach rechtlicher Prüfung ausdrücklich."
    short,
  scopeCase "TWO-MONTHS-AGREED" "Für den kürzeren Schulaufenthalt haben die Parteien die entsprechende Anwendung vereinbart."
    agreedShort,
  scopeCase "INTERNSHIP-AGREED" "Der Vertrag umfasst ein geregeltes Praktikum und Aufenthalt in der ausländischen Gastfamilie. Die entsprechende Anwendung ist vereinbart."
    internship,
  scopeCase "INTERNSHIP-AGREEMENT-OPEN" "Beim geregelten Praktikum bleibt der Vertragsinhalt zur entsprechenden Anwendung offen."
    {internship with applicationAgreedForShortOrInternship := .unknown},
  scopeCase "SAME-STATE" "Die Familie lebt im für diesen Fall rechtlich als Herkunftsstaat belegten Staat."
    {original with hostState := original.homeState},
  performCase "BOTH-DUTIES-FULFILLED" "Die Gastschülerin hat für beide Tätigkeiten mitgewirkt. Angemessene Unterkunft, Betreuung und Schulorganisation wurden tatsächlich bereitgestellt."
    original cooperation housing education,
  performCase "FAMILY-CARE-MISSING" "Die Unterkunft ist bereitgestellt, die Betreuung ist im konkreten Aufnahmeland unzureichend."
    original cooperation {housing with careAppropriateUnderLocalConditions := .no} education,
  performCase "DIFFERENT-COOPERATION" "Die Mitwirkung bei der Familienunterbringung fehlt. Die Gastschülerin hat bei der Schulorganisation mitgewirkt."
    original {cooperation with cooperationForHostFamily := .no} housing education,
  performCase "ATTENDANCE-UNPROVEN" "Der Platz ist organisiert. Ob die Voraussetzungen für ein geregeltes Schulprogramm geschaffen wurden, ist offen."
    original cooperation housing {education with conditionsActuallyEnableRegularAttendance := .unknown},
  performCase "FAMILY-ARRIVAL-PRIOR-TO-CONTRACT" "Die als Aufnahme bezeichnete Handlung liegt zeitlich vor dem Abschluss des geprüften Gastschulvertrags."
    original cooperation {housing with actuallyPlaced := event "Aufnahme vor Vertragsabschluss" 75} education,
  performCase "SCHOOL-ORGANISED-ONLY-LATER" "Die erste Organisation des Schulbesuchs ist erst nach dem rechtlich maßgeblichen Bildungsabschnitt erfolgt."
    original cooperation housing {education with arrangementsMade := event "Schulplatz erst nach dem Schulabschnitt" (41 * day)},
  compensationCase "SECTION-651H-PREPARATION-AND-ADVICE" "Angemessene Vorbereitung und zutreffende Angaben liegen beim Rücktritt vor. Die Belehrungsgrenze ist am letzten rechtlich zulässigen Zeitpunkt eingehalten."
    fullyPrepared timeline (.individual settlement),
  compensationCase "SECTION-651H-FLAT-RATE" "Dieselben Voraussetzungen liegen vor. Für den konkreten Rücktritt ist eine angemessene Pauschale wirksam vereinbart."
    fullyPrepared timeline (.flat flat),
  compensationCase "FAMILY-ASSIGNMENT-MISSING" "Die genannte Familie ist nach Prüfung nicht die für diese Ankunft bestimmte Familie."
    {fullyPrepared with advice.family.familyAssignedForArrivalOfThisPupil := .no} timeline (.individual settlement),
  compensationCase "LOCAL-CONTACT-DOES-NOT-TAKE-REMEDY-REQUESTS" "Die genannte Kontaktstelle nimmt für diesen Aufenthalt nachweislich keine Abhilfeverlangen entgegen."
    {fullyPrepared with advice.localContact.actuallyReachableAndCanTakeRequestsForRemedy := .no} timeline (.individual settlement),
  compensationCase "ADVICE-ONE-TICK-LATE" "Name, Anschrift und Kontakt sind vollständig, gehen aber nach dem rechtlich bestimmten letzten Zeitpunkt zu."
    {fullyPrepared with advice := afterDeadline} timeline (.individual settlement),
  compensationCase "PREPARATION-AFTER-WITHDRAWAL" "Die angemessene Vorbereitung erfolgt erst nach dem wirksamen Rücktritt."
    {fullyPrepared with preparation := afterWithdrawal} timeline (.individual settlement),
  compensationCase "ADVICE-BEFORE-FORMAL-AGREEMENT" "Die Angaben wurden früh in der Vertragsanbahnung bereitgestellt und sind rechtlich genau dem später geschlossenen Vertrag zugeordnet."
    {fullyPrepared with advice := sinceBeforeContract} timeline (.individual settlement),
  compensationCase "ADVICE-DATE-OPEN" "Der rechtlich zugeordnete letzte Zeitpunkt zwei Wochen vor Reiseantritt ist nicht festgestellt."
    fullyPrepared {timeline with latestInformation := .unknown} (.individual settlement),
  compensationCase "ACTUAL-DEPARTURE-BEFORE-NOMINAL-START" "Der tatsächlich vorgezogene Reiseantritt liegt vor dem Rücktritt, der ursprünglich angesetzte Beginn danach."
    fullyPrepared earlyActualDeparture (.individual settlement),
  compensationCase "WITHDRAWAL-AT-ACTUAL-DEPARTURE-MARKER" "Rücktritt und tatsächlicher Antritt sind bei gleicher Zeitmarke belegt. Ihre Reihenfolge bleibt offen."
    fullyPrepared actualDepartureAtWithdrawal (.individual settlement),
  compensationCase "NO-COMPENSATION-UNDER-SECTION-651H-THREE" "Im konkreten Rücktritt sind die außergewöhnlichen Umstände nach § 651h Abs. 3 festgestellt."
    {fullyPrepared with exceptionalCircumstancesExcludeUnderSection651h := .yes} timeline (.individual settlement),
  windingCase "SPECIAL-CLOSEOUT" "Die Kündigung geht während der Reise zu. Ohne belegtes Kündigungsrecht nach § 651l sind ersparte Kosten abzuziehen und notwendige Maßnahmen zu treffen."
    winding timeline balance,
  windingCase "TERMINATION-BEFORE-ACTUAL-DEPARTURE" "Die Kündigung geht vor tatsächlichem Reiseantritt zu. Der besondere Preis- und Abwicklungspfad bleibt für diesen Vorgang ausgeschlossen."
    beforeDeparture timeline {balance with ending := earlyExit.declaration.issued.name},
  windingCase "TERMINATION-AT-DEPARTURE-MARKER" "Zugang der Kündigung und tatsächlicher Reiseantritt liegen auf derselben Zeitmarke. Die Reihenfolge bleibt offen."
    winding startsAtReceipt balance,
  windingCase "SECTION-651L-APPLIES" "Für denselben Vertrag und Zeitpunkt sind erheblicher Reisemangel und erfolglose Abhilfefrist unabhängig von einer zusätzlichen Kündigung nach § 651l nachgewiesen."
    ordinaryCanBeUsed timeline balance,
  windingCase "SECTION-651L-OPEN" "Ob der Reisende beim Zugehen der Erklärung auch nach § 651l kündigen könnte, bleibt offen."
    {winding with priority := .unknown} timeline balance,
  windingCase "TERMINATION-AT-COMPLETION-MARKER" "Kündigung und Reisebeendigung liegen auf derselben Zeitmarke. Die Reihenfolge ist ungeklärt."
    winding closedAtReceipt balance,
  windingCase "SAVINGS-OPEN" "Die besondere Kündigung steht fest. Die Höhe der rechtlich einschlägigen Ersparnis wird noch geprüft."
    winding timeline {balance with costsSaved := .unknown},
  windingCase "NO-POSITIVE-PRICE-BALANCE" "Die vollständig festgestellten Ersparnisse erreichen oder übersteigen den vereinbarten Preis."
    winding timeline {balance with costsSaved := .found 60000}
]⟩

end GermanLegalLean.BGB.GuestSchoolCases
