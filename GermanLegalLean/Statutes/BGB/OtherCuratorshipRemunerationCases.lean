import GermanLegalLean.Statutes.BGB.OtherCuratorshipRemuneration
import GermanLegalLean.Statutes.BGB.OtherCuratorshipOfficeCases

namespace GermanLegalLean.BGB.OtherCuratorshipRemunerationCases

open OtherCuratorshipRemuneration
open OtherCuratorshipGroundsCases (absenceContext)
open OtherCuratorshipOfficeCases (absenceKey appointment actualLifting regained event formalDeath completed probateReview probateCtx)
open Std.Time (PlainDate)

def makeClaim (id : String) (kind : FeeKind) (payee : String := "M. Brehm") : ClaimKey :=
  ⟨absenceKey,id,"Jana Kern",payee,kind⟩

def resources (k : ClaimKey) (status : ResourceFinding) : Resources := ⟨k,absenceContext.assessedAt,status,.yes⟩

def makeReview (key : ClaimKey) (category : Category) (status : ResourceFinding)
    (institution : String := "") : Review :=
  ⟨absenceContext,appointment,key,⟨absenceKey,category,institution,.yes,.yes⟩,.yes,
    some (resources key status),.yes⟩

def feeKey : ClaimKey := makeClaim "Mietverwaltungsvergütung Januar" .hourlyFee
def feeReview : Review := makeReview feeKey .independent .indigent
def nonIndigent : Review := makeReview feeKey .independent .notIndigent
def work (key : ClaimKey := feeKey) : Service :=
  ⟨key,event "Brehm hat Mietunterlagen abgeglichen" 330,90,"Abgleich Mietkonto und Unterlagen für den Versicherer",
    .yes,.yes,.notCharged .yes⟩

def rate26 : Rate := .statutoryTier (.baseTier .yes) .unresolved
def rate33 : Rate := .statutoryTier (.vocational .yes) (.presumed .yes .yes)
def rate44 : Rate := .statutoryTier (.university .yes) (.actual .yes)
def custom : RateAssessment := ⟨feeKey,5000,absenceContext.assessedAt,.yes,.yes,.yes,.yes⟩
def kass : Payer := .treasury "Landeskasse Sachsen"

def date (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) :
    Deadlines.Date := PlainDate.ofYearMonthDayClip year month day

def startDay := date 2027 1 18
def finalDay := date 2028 4 18
def calendar : AdultCareExpenseDeadlines.FilingCalendar :=
  ⟨"Leipzig", [⟨finalDay,"Leipzig",.no⟩], .yes⟩

def term (key : ClaimKey := feeKey) (assessment : Deadlines.Date := date 2027 8 3) : FilingReview :=
  ⟨key,⟨event "Forderung einschließlich tatsächlich angefallener Aufwandsposition entstanden" 344,startDay,.yes⟩,
    .yes,assessment,.yes,calendar,.ordinary .yes,none,.yes⟩

def lateReview : FilingReview := term feeKey (date 2028 4 19)
def filed : Filing :=
  ⟨feeKey,⟨event "Gerichtseingang am letzten Tag" 440,finalDay,.yes⟩,
    .atCuratorshipCourt "AG Leipzig",.yes,.yes,.found (.ofCents 6600),.unknown⟩

def courtDeadline : CourtDeadline :=
  ⟨feeKey,⟨event "Rechtmäßig verlängerte gerichtliche Ausschlussfrist" 400,date 2028 3 10,.yes⟩,
    date 2028 6 1,.yes⟩

def timelyDue : FilingReview := {lateReview with filing := some filed}

def aliasWithDeadline : FilingReview := {timelyDue with
  asOf := date 2028 6 2
  term := .setByCourt {courtDeadline with order.event.name := filed.received.event.name}}
def amountExpected := Amount.ofCents 6600

def associationReview : Review :=
  makeReview (makeClaim "Aufwand des Vereins" .expenseRefund "Verein zur Rechtshilfe") .associationOfficer .notIndigent "Verein zur Rechtshilfe"
def associationCost : Expense :=
  ⟨associationReview.key,event "Akte beruflich angeforderte Registerkopie" 332,460,"Konkrete Registerkopie",
    .yes,.yes,.no,.no⟩

def publicReview (kind : FeeKind := .expenseRefund) : Review :=
  makeReview (makeClaim "Anspruch der Behörde in der zugeordneten Rolle" kind "Jugendamt A") .publicAuthority .notIndigent "Jugendamt A"
def publicCost (kind : FeeKind := .expenseRefund) : Expense := {associationCost with claim := (publicReview kind).key}

def ordinaryExpenseReview (kind : FeeKind) : Review :=
  makeReview (makeClaim "Geplanter oder bewirkter Einzelaufwand" kind) .independent .notIndigent

def independentExpense (kind : FeeKind) : Expense :=
  {(publicCost kind) with claim := (ordinaryExpenseReview kind).key, professionalServiceInLieuOfFee := .yes}

def handover : Analogy :=
  ⟨probateReview.decision.key,.handoverAfterEnd,"Das verwahrte Original muss an die nun festgestellte Erbin",
    probateCtx.assessedAt,.yes,.absentAfterReview .yes⟩
def transfer : ExitTransfer :=
  ⟨probateReview.decision.key,"Original der Verwaltungsvollmacht",.obtainedDocument,
    "Die rechtlich bestätigte Erbin N. Bauer",.yes,.yes⟩
def foreignAnalogy : Analogy := {handover with
  analogue := .anotherAdultCareRule "§ 125 BGB"
  issue := "Behauptung einer entsprechenden Anwendbarkeit der allgemeinen Formvorschrift"}

def foreignAccrual : FilingReview := {term feeKey with
  claim := {feeKey with reference := "Eine andere Forderung"}
  accrual.event := event "Entstehung der anderen Forderung" 315}

def unverifiedAssets : Review := {feeReview with
  resourceAssessment := some {resources feeKey .indigent with legallyDeterminedUnder1880ForThisClaim := .no}}

def automatic : Analogy :=
  ⟨absenceKey,.automaticEndOnActualDeath,"Wirkung des tatsächlichen Todes des Abwesenden",
    absenceContext.assessedAt,.yes,.absentAfterReview .yes⟩

private def report (id description : String) (c : OtherCuratorshipOffice.Subject) (refs : List String)
    (guard : Guard) : Branch String :=
  ⟨id,refs,c.key.docket ++ " · " ++ c.key.interest ++ " · " ++ c.scope.subject,description,guard,none⟩

private def caseReport (id description : String) (c : OtherCuratorshipOffice.Subject)
    (findings : List (Branch String)) : PackageCase :=
  ⟨id,description,findings,some c.assessedAt,[],[
    "Einzelanspruch aus dem im Fall vorgegebenen Rechtsregime. Beurteilung der Fachkenntnisse, des konkret einzusetzenden Vermögens und gerichtlicher Verfahrensakte erfolgt auf Grundlage der bezeichneten Eingaben."]⟩

private def analogyCase (id description : String) (a : Analogy) (d : OtherCuratorshipOffice.Decision)
    (c : OtherCuratorshipOffice.Subject) (handoverProof : Option EndEvidence := none) : PackageCase :=
  caseReport id description c ([
    report "1888-corresponding-rule-applies" ("Entsprechende Anwendung für die konkrete Frage · " ++ a.issue)
      c [correspondenceSource] (a.applies d c)] ++
    handoverProof.toList.map (fun evidence =>
      report "1888-1872-specific-handover-is-owed"
        ("Die Urkunde ist an die hierfür Berechtigte herauszugeben · " ++ transfer.recipient)
        c [correspondenceSource,handoverSource] (transfer.owed a d c evidence)))

private def feeCase (id description : String) (review : Review) (service : Service) (rate : Rate) (payer : Payer)
    (record : Option FilingReview := none) (award : Option Award := none) : PackageCase :=
  let (potential,proof) := service.fee review rate
  let (hourly,rateProof) := rate.amountAndProof review
  let c := review.subject
  let render := fun (amount : Option Amount) => amount.map Amount.text |>.getD "Betrag offen"
  let individual := match rate with
    | .individual _ =>
      [report "1888-individual-hourly-rate" ("Individueller Stundensatz · " ++ render (hourly.map Amount.ofCents))
        c [nonIndigentSource] (.all [review.applies,service.qualifies review,rateProof])]
    | .statutoryTier _ _ =>
      let evidence := review.resource .notIndigent nonIndigentSource
      if evidence.established then
        [report "1888-individual-rule-displaces-standard-hourly-tier"
          "Die belegte Nichtmittellosigkeit verlangt den individuellen Stundensatz."
          c [nonIndigentSource] (.all [review.applies,service.qualifies review,evidence])]
      else []
    | .unresolved => []
  caseReport id description c ([
    report "1888-statutory-professional-fee-determined" ("Zugeordnete Vergütung für die nachgewiesene Tätigkeit · " ++ render potential)
      c [paymentSource] proof,
    report "1888-professional-fee-currently-due" ("Materieller Anspruch, Zahlungsschuldner und zeitlicher Bestand · " ++ render potential)
      c [paymentSource] (review.feeDue service rate payer record)] ++ individual ++
    award.toList.map (fun a =>
      report "1888-payment-award-actually-operative" ("Tatsächlich ergangene Zahlungsbewilligung · " ++ a.approved.text)
        c [paymentSource] (a.effective review payer)))

private def expenseCase (id description : String) (review : Review) (e : Expense) (payer : Payer)
    (record : Option FilingReview := none) : PackageCase :=
  caseReport id description review.subject [
    report "1888-professional-expense-basis" ("Konkreter Aufwendungstatbestand · " ++ e.expense)
      review.subject [paymentSource] (e.qualifies review payer),
    report "1888-professional-expense-currently-due" ("Anspruch und zeitlicher Bestand · " ++ (Amount.ofCents e.paidOrExpectedCents).text)
      review.subject [paymentSource] (review.expenseDue e payer record)]

set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

theorem corresponding_handover_depends_on_the_actual_end_and_specific_statutory_exception :
    (transfer.owed handover probateReview.decision probateCtx (.byCompletion completed)).established = true ∧
    (transfer.owed handover probateReview.decision probateCtx
      (.byCompletion {completed with legallyCompletelySettledThisMatter := .unknown})).established = false ∧
    (automatic.applies appointment absenceContext).established false = true ∧
    ({handover with specialRules := .excludes "Individuell geprüfte Herausgabe-Sondernorm" .yes}.applies
      probateReview.decision probateCtx).established false = true := by decide +kernel

theorem the_three_current_statutory_hourly_tiers_and_individual_rate_have_distinct_prerequisites :
    (rate26.amountAndProof feeReview).1 = some 2600 ∧
    (rate33.amountAndProof feeReview).1 = some 3300 ∧
    (rate44.amountAndProof feeReview).1 = some 4400 ∧
    ((work feeKey).fee feeReview rate44).1 = some (Amount.ofCents 6600) ∧
    ((work feeKey).fee feeReview rate44).2.established = true ∧
    ((work feeKey).fee nonIndigent (.individual custom)).1 = some (Amount.ofCents 7500) ∧
    ((work feeKey).fee nonIndigent (.individual custom)).2.established = true ∧
    ((work feeKey).fee nonIndigent rate44).2.established false = true ∧
    ((work feeKey).fee nonIndigent (.individual {custom with complexitySpecificallyWeighed := .unknown})).2.established = false := by decide +kernel

theorem judicial_award_and_the_basis_of_the_specific_professional_claim_are_separate :
    (feeReview.feeDue (work feeKey) rate44 kass (some (term feeKey))).established = true ∧
    (feeReview.feeDue (work feeKey) rate44 .protectedPerson (some (term feeKey))).established false = true ∧
    (feeReview.feeDue (work feeKey) rate44 kass none).established = false ∧
    (Award.effective ⟨feeKey,event "Erteilte gerichtliche Bewilligung" 470,"AG Leipzig",kass,.ofCents 6600,.yes⟩
      feeReview kass).established = true ∧
    (Award.effective ⟨{feeKey with reference := "Ein Nachbaranspruch"},event "Erteilte Bewilligung des Nachbaranspruchs" 470,
        "AG Leipzig",kass,.ofCents 6600,.yes⟩ feeReview kass).established = false := by decide +kernel

theorem filing_fictions_preserve_only_the_identified_claim_within_the_checked_limit :
    (timelyDue.saved feeReview kass amountExpected).established = true ∧
    ({timelyDue with filing := some {filed with route := .againstProtectedPerson "Jana Kern"}}.saved
      feeReview kass amountExpected).established = true ∧
    (lateReview.survives feeReview kass amountExpected).established false = true ∧
    ({timelyDue with filing := some {filed with determinedAmount := .found (.ofCents 3200)}}.saved
      feeReview kass amountExpected).established = false ∧
    ({timelyDue with term := .setByCourt courtDeadline, filing := some {filed with determinedAmount := .unknown}}.saved
      feeReview kass amountExpected).established = false ∧
    ({lateReview with term := .ordinary .no}.survives feeReview kass amountExpected).established false = false ∧
    (({timelyDue with
        term := .setByCourt courtDeadline
        filing := some {filed with determinedAmount := .found (.ofCents 3200)}}.saved
      feeReview kass amountExpected).gaps.any (fun (premise : Premise) => premise.evidence == Evidence.disputed)) = true := by decide +kernel

theorem association_and_public_authority_do_not_get_the_individual_claims_by_default :
    (associationCost.qualifies associationReview .protectedPerson).established = true ∧
    ({associationCost with generalAdministrativeCosts := .yes}.qualifies associationReview .protectedPerson).established false = true ∧
    ({associationCost with claim.payee := "M. Brehm"}.qualifies
      (makeReview {associationReview.key with payee := "M. Brehm"} .associationOfficer .notIndigent "Verein zur Rechtshilfe")
      .protectedPerson).established false = true ∧
    ((publicCost .expenseRefund).qualifies (publicReview .expenseRefund) .protectedPerson).established = true ∧
    ({publicCost .expenseAdvance with actuallyIncurred := .no}.qualifies (publicReview .expenseAdvance) .protectedPerson).established false = true ∧
    ((work (publicReview .hourlyFee).key).qualifies (publicReview .hourlyFee)).established false = true := by decide +kernel

theorem actual_expenses_and_replacement_of_professional_service_have_separate_routes :
    ({independentExpense .expenseAdvance with actuallyIncurred := .no}.qualifies
      (ordinaryExpenseReview .expenseAdvance) .protectedPerson).established = true ∧
    ({independentExpense .expenseAdvance with actuallyIncurred := .yes}.qualifies
      (ordinaryExpenseReview .expenseAdvance) .protectedPerson).established false = true ∧
    ((independentExpense .professionalServiceRefund).qualifies
      (ordinaryExpenseReview .professionalServiceRefund) .protectedPerson).established = true ∧
    ({independentExpense .professionalServiceRefund with professionalServiceInLieuOfFee := .no}.qualifies
      (ordinaryExpenseReview .professionalServiceRefund) .protectedPerson).established false = true := by decide +kernel

theorem unsupported_analogy_names_do_not_activate_an_existing_or_external_legal_rule :
    (foreignAnalogy.applies probateReview.decision probateCtx).established = false ∧
    (foreignAnalogy.applies probateReview.decision probateCtx).established false = false ∧
    (handover.applies probateReview.decision probateCtx).established = true := by decide +kernel

theorem a_foreign_filing_and_unverified_assets_leave_the_dependencies_open :
    (feeReview.feeDue (work feeKey) rate44 kass (some foreignAccrual)).established = false ∧
    (feeReview.feeDue (work feeKey) rate44 kass (some foreignAccrual)).established false = false ∧
    (foreignAccrual.saved feeReview kass amountExpected).established false = false ∧
    (unverifiedAssets.owesFrom kass).established false = false ∧
    (unverifiedAssets.owesFrom .protectedPerson).established false = false := by decide +kernel

theorem positive_court_order_and_judicial_receipt_cannot_share_one_event_at_distinct_times :
    (aliasWithDeadline.saved feeReview kass amountExpected).established = false ∧
    ((aliasWithDeadline.saved feeReview kass amountExpected).gaps.any (fun p => p.evidence == Evidence.disputed)) = true ∧
    (aliasWithDeadline.survives feeReview kass amountExpected).established = false ∧
    ({aliasWithDeadline with asOf := date 2028 5 30}.survives feeReview kass amountExpected).established = true ∧
    ({aliasWithDeadline with term := .setByCourt courtDeadline}.survives feeReview kass amountExpected).established = true := by decide +kernel

def package : Package := ⟨"other-curatorship-remuneration","Entsprechende Anwendung, Vergütung und Aufwendungen der Pflegschaft",[
  analogyCase "V1888-herausgabe-nach-einzelerledigung" "Die einzelne Aufgabe ist erledigt. Die nach der Bestellung erlangte Urkunde ist der rechtlich Berechtigten herauszugeben." handover probateReview.decision probateCtx (some (.byCompletion completed)),
  analogyCase "V1888-aufgabe-noch-offen" "Die analoge Vorschrift ist einschlägig. Rechtliche Erledigung und daraus abhängige augenblickliche Herausgabe sind noch ungeklärt."
    handover probateReview.decision probateCtx (some (.byCompletion {completed with legallyCompletelySettledThisMatter := .unknown})),
  analogyCase "V1888-spezialregel-tod-verdraengt" "Für die Abwesenheitspflegschaft greift der besondere Aufhebungsweg bei tatsächlichem Tod." automatic appointment absenceContext,
  analogyCase "V1888-vergutung-nach-vbvg-eins-bis-sechs" "Die betrachtete Betreuungsvergütungsregel wird durch den besonderen Vergütungsanknüpfungspunkt der Pflegschaft verdrängt."
    {automatic with analogue := .adultCareProfessionalFees,issue := "Tarifregime für konkrete professionelle Tätigkeit"} appointment absenceContext,
  analogyCase "V1888-andere-reichweite-offen" "Die benannte mögliche Anschlussregel benötigt eine eigene rechtliche Analogiebewertung."
    {automatic with
      analogue := .anotherAdultCareRule "§ 1862 BGB"
      issue := "Aufsicht im konkreten Wirkungskreis"
      matchingRolesAndPurpose := .unknown
      specialRules := .unresolved} appointment absenceContext,
  analogyCase "V1888-fremde-formnorm-behauptet" "Die Akte nennt § 125 BGB. Eine entsprechende betreuungsrechtliche Herleitung ist anhand dieser Angabe offen."
    foreignAnalogy probateReview.decision probateCtx,
  feeCase "V1888-mittellos-grundsatz-26" "Mittellosigkeit ist festgestellt. Kein nachgewiesener höherer Satz, die 90 notwendigen Minuten sind belegt."
    feeReview (work feeKey) rate26 kass (some (term feeKey)),
  feeCase "V1888-mittellos-ausbildung-33" "Der abgeschlossene relevante Lehrgang und die konkreten Voraussetzungen der Nutzbarkeitsvermutung tragen 33 Euro je Stunde."
    feeReview (work feeKey) rate33 kass (some (term feeKey)),
  feeCase "V1888-mittellos-hochschule-44" "Tatsächlich nutzbare Hochschulkenntnisse tragen im Grundtarif 44 Euro je Stunde."
    feeReview (work feeKey) rate44 kass (some (term feeKey)),
  feeCase "V1888-umsatzsteuer-gesondert" "Rechtlich zugeordneter zusätzlicher Umsatzsteuerbetrag wird zum ermittelten Honorar addiert."
    feeReview {work feeKey with vat := .applicable 1254 .yes} rate44 kass (some (term feeKey)),
  feeCase "V1888-nicht-mittellos-individuell-50" "Vermögen und alle drei Kriterien sind geprüft. 50 Euro je Stunde sind im Einzelfall bestimmt."
    nonIndigent (work feeKey) (.individual custom) .protectedPerson (some (term feeKey)),
  feeCase "V1888-nicht-mittellos-schwierigkeit-offen" "Die Kenntnisse und der Umfang stehen fest. Die Schwierigkeit und ihre individuelle Auswirkung sind noch nicht belegt."
    nonIndigent (work feeKey) (.individual {custom with complexitySpecificallyWeighed := .unknown}) .protectedPerson (some (term feeKey)),
  feeCase "V1888-nicht-mittellos-tabelle-ausgeschlossen" "Bei einem nicht mittellosen Pflegling wird der Tabellenstundensatz vorgelegt."
    nonIndigent (work feeKey) rate44 .protectedPerson (some (term feeKey)),
  feeCase "V1888-bewilligung-separat" "Der Anspruch kraft gesetzlicher Voraussetzungen und die tatsächlich konkret erteilte richterliche Zahlungsbewilligung sind belegt."
    feeReview (work feeKey) rate44 kass (some (term feeKey))
    (some ⟨feeKey,event "Zahlungsbewilligung" 470,"AG Leipzig",kass,.ofCents 6600,.yes⟩),
  feeCase "V1888-falscher-vbvg-rechtsstand" "Die Übergangsprüfung nach § 19 ergibt, dass der aktuelle Tarif für die frühere Tätigkeit nicht gilt."
    {feeReview with remunerationActCurrentForThisDefinedTimeSlice := .no} (work feeKey) rate44 kass (some (term feeKey)),
  feeCase "V1888-fehlende-rechtliche-mittellosigkeitspruefung" "Eine Benennung der Mittellosigkeit liegt vor. Ihre Zuverlässigkeit für die konkret geltend gemachte Forderung ist ausdrücklich nicht bestätigt."
    unverifiedAssets (work feeKey) rate44 kass (some (term feeKey)),
  feeCase "V1888-fremde-fristakte" "Die eingereichte Fristenakte datiert eine andere Forderung. Die rechtliche Behandlung der aktuellen Forderung bleibt offen."
    feeReview (work feeKey) rate44 kass (some foreignAccrual),
  feeCase "V1888-letzter-tag-gericht" "Die gerichtliche Geltendmachung beim zuständigen Pflegschaftsgericht erreicht den gerichtlichen Empfänger am letzten Tag."
    feeReview (work feeKey) rate44 kass (some timelyDue),
  feeCase "V1888-ablauf-ohne-eingang" "Die 15 Monate sind abgelaufen. Die vollständige Akte enthält nach Prüfung keine Geltendmachung."
    feeReview (work feeKey) rate44 kass (some lateReview),
  feeCase "V1888-behauptete-vollforderung-nur-teilbetrag" "Die Akte beziffert 32 Euro, behauptet aber zugleich die Geltendmachung aller 66 Euro."
    feeReview (work feeKey) rate44 kass (some {timelyDue with filing := some {filed with determinedAmount := .found (.ofCents 3200)}}),
  feeCase "V1888-gesetzliche-frist-verneint-ersatzfrist-offen" "Die gesetzliche Frist ist ausdrücklich verdrängt. Die konkrete Ersatzfrist und ihr Ablauf sind noch offen."
    feeReview (work feeKey) rate44 kass (some {lateReview with term := .ordinary .no}),
  feeCase "V1888-gerichtliche-verlaengerung-voll-beziffert" "Die wirksam verlängerte, belegt belehrte Frist hat einen fristgerechten und vollständig bezifferten Eingang."
    feeReview (work feeKey) rate44 kass (some {timelyDue with term := .setByCourt courtDeadline}),
  feeCase "V1888-gerichtliche-verlaengerung-nur-teilbetrag" "Die verlängerte richterliche Frist steht fest. Die tatsächlich als voll bezeichnete Geltendmachung ist nur zum Teil beziffert."
    feeReview (work feeKey) rate44 kass (some {timelyDue with
      asOf := date 2028 6 2
      term := .setByCourt courtDeadline
      filing := some {filed with determinedAmount := .found (.ofCents 3200)}}),
  feeCase "V1888-fristgericht-und-eingang-dieselbe-kennung" "Zwei positiv zugeordnete Vorgänge tragen dieselbe Ereigniskennung zu verschiedenen Zeiten. Nach Fristablauf bleibt der Bestand der eingeklagten Forderung streitig."
    feeReview (work feeKey) rate44 kass (some aliasWithDeadline),
  expenseCase "V1888-verein-selbst-anspruch" "Der Verein verlangt die notwendigen Kosten einer konkreten amtlichen Kopie."
    associationReview associationCost .protectedPerson (some (term associationReview.key)),
  expenseCase "V1888-verein-verwaltungskosten-ausgeschlossen" "Die beanspruchten Kosten betreffen allgemeine Verwaltungsarbeit des Vereins."
    associationReview {associationCost with generalAdministrativeCosts := .yes} .protectedPerson (some (term associationReview.key)),
  expenseCase "V1888-behoerde-aufwand-nicht-mittellos" "Jugendamt verlangt unter den geprüften Voraussetzungen den Ersatz notwendiger tatsächlicher Ausgaben."
    (publicReview .expenseRefund) (publicCost .expenseRefund) .protectedPerson (some (term (publicReview .expenseRefund).key)),
  expenseCase "V1888-behoerde-kein-vorschuss" "Die Behörde macht im konkreten Amt lediglich einen Vorschuss auf noch nicht aufgewendete Mittel geltend."
    (publicReview .expenseAdvance) {publicCost .expenseAdvance with actuallyIncurred := .no} .protectedPerson,
  expenseCase "V1888-selbstaendiger-vorschuss" "Der selbstständige Profi braucht den nachgewiesen erforderlichen Vorschuss für künftig anfallende notwendige Ausgaben."
    (ordinaryExpenseReview .expenseAdvance) {independentExpense .expenseAdvance with actuallyIncurred := .no} .protectedPerson,
  expenseCase "V1888-einzelner-berufsdienst-statt-zeitverguetung" "Tatsächlich erbrachter notwendiger Berufsdienst wird anstelle einer Zeitvergütung aufwendungsbezogen geltend gemacht."
    (ordinaryExpenseReview .professionalServiceRefund) (independentExpense .professionalServiceRefund) .protectedPerson
    (some (term (ordinaryExpenseReview .professionalServiceRefund).key))
]⟩

end GermanLegalLean.BGB.OtherCuratorshipRemunerationCases
