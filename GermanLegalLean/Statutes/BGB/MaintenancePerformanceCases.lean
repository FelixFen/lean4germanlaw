import GermanLegalLean.Statutes.BGB.ChildMinimumMaintenance
import GermanLegalLean.Statutes.BGB.ChildMaintenanceCredits

namespace GermanLegalLean.BGB.MaintenancePerformanceCases

open MaintenancePerformance ChildMinimumMaintenance ChildMaintenanceCredits
open RelativeSupport (Review Kinship AgeEvidence)
open PerformanceBreach (Occurrence)
open Deadlines (Date)
open Std.Time
open Std.Internal (Rat)

def point : Review := ⟨⟨"Kindesunterhalt US-32","Janne","Pat","konkreter Zahlungsmonat"⟩,20,55,.yes⟩
def date (year : Year.Offset) (month : Month.Ordinal) (day : Day.Ordinal) : Date := PlainDate.ofYearMonthDayClip year month day
def mon : ClaimMonth := ⟨point.context,date 2026 6 3,.yes⟩
def linkedEvent (id : String) (time : Tick) (day : Date) : DatedClaimEvent := ⟨point.context,⟨id,time,.yes⟩,day,.yes⟩
def basis : MaintenancePerformance.Basis := .determined point.context "gesetzlich begründeter und konkret belegter Titel US-32" .yes

private def family (r : Review) : Kinship :=
  ⟨r.context,⟨r.key.creditor,r.key.debtor,⟨r.key.creditor,[⟨r.key.debtor,.yes⟩]⟩,{},{},.no,.yes⟩⟩
private def alternative : AlternativeRequest :=
  ⟨point.context,"Pat",.other "Konkret bestimmte Sachleistungen und persönliche Unterkunft","Unmittelbarer besonderer Bedarf der berechtigten Person",.yes⟩
private def effectivePermission := MethodRule.authorizedDeviation alternative
  (linkedEvent "Die beantragte andere Leistungsart wird rechtlich gestattet" 15 (date 2026 5 31)) .yes
private def parent : ParentDetermination := ⟨point.context,family point,"Pat",
  linkedEvent "Pat legt Art und Leistungszeit im Voraus fest" 14 (date 2026 5 25),
  .other "Konkret geeignete Betreuung und Leistung im eigenen Haushalt",date 2026 6 1,date 2026 6 30,.yes,.yes,11,.yes,
  .noPersonalCustody .yes .yes,.yes⟩
private def regular : MethodRule := .ordinary .yes
private def monthly : MonthlyGrant := ⟨point.context,mon,basis,regular,.found ⟨point.context,55700,.yes⟩⟩
private def death := RecipientDeath.mk "Janne" (linkedEvent "Janne verstirbt im bestätigten Monat" 35 (date 2026 6 22)) .yes

private def verifiedAge : AgeCalendar := ⟨mon,date 2014 6 28,.yes⟩
private def minimum : MinimumRequest := ⟨point.context,verifiedAge,family point,⟨point.context,.yes⟩⟩
private def ordinance : OrdinanceVersion := ⟨point.context,.yes⟩
private def percent : RatioInput := ⟨point.context,105789,1000,.yes⟩
private def almostOneHundred := {percent with numerator := 100099}
private def annual (year : Year.Offset) (amount : Nat) : AnnualQualification :=
  ⟨⟨point.context,date year 6 3,.yes⟩,year.toInt,amount,.yes⟩
private def seventhIssuer : IssuerReview := ⟨.justice,"Siebte Änderungsverordnung BGBl. 2024 I Nr. 359",date 2024 11 15,date 2021 12 8,
  "Im Original zitierter § 1 Abs. 2 ZustAnpG in Verbindung mit Organisationserlass vom 8. Dezember 2021",.unknown⟩

private def documentedCare : Allocation :=
  let caregiver := {point with key.debtor := "Jo"}
  .byCare ⟨point.context,"Jo",family caregiver,⟨point.context,11,.yes,.yes,.yes,.unknown⟩,.yes⟩

private def initialKindergeld : BenefitPosition :=
  ⟨point.context,"Feststellung KD-16","Janne",.yes,26301,.identified "Nicht gemeinschaftliches weiteres Kind" "Separate Erhöhungsposition Kindergeld" 2301 .yes,.statutoryKindergeld⟩
private def standaloneBenefit : BenefitPosition :=
  ⟨point.context,"Besondere Familienleistung BL-3","Janne",.yes,14000,.none "Vollständiger Bescheid BL-3" .yes,
    .otherChildBenefit "Konkret zugeordnete regelmäßig wiederkehrende fiktive Ersatzleistung"⟩
private def replacement : ReplacementCase :=
  ⟨standaloneBenefit,"Konkret bestätigter Teilausschluss des Kindergeldanspruchs im Fall BL-3",.yes,.yes,12000,.unknown⟩
private def noExclusion := {replacement with exactlyThisPartOfPaymentLegallyExcludesKindergeld := .no}
private def missingExclusion := {replacement with exactlyThisPartOfPaymentLegallyExcludesKindergeld := .unknown}
private def tooMuchReplacement := {replacement with qualifiedPartCents := 15000}
private def withCare : CashNeedReview :=
  ⟨point.context,⟨point.context,55800,.yes⟩,.kindergeld initialKindergeld,documentedCare⟩

private def isOpen (g : Guard) : Bool := !g.established && !g.established false
private def isDisputed (g : Guard) : Bool := isOpen g && g.gaps.any (·.evidence == Evidence.disputed)
private def exactNat (expect n : Nat) : Guard := .check s!"Berechneter Betrag oder Zahlenwert entspricht genau {expect}" (n == expect)
private def amountsAre (expectedCredit expectedNeed credit need : Rat) : Guard :=
  .check s!"Berücksichtigte Leistung {credit} Cent; verbleibender Bedarf {need} Cent" (credit == expectedCredit && need == expectedNeed)
private def bandIs (expected actual : Band) : Guard := .check "Die gesetzliche Altersstufe betrifft diesen Monat" (expected == actual)

set_option maxRecDepth 33000
set_option maxHeartbeats 120000000

theorem a_special_ground_entitles_the_debtor_to_seek_permission_without_changing_payment_by_itself :
    (regular.requires point basis mon .periodicCash).established ∧
    (alternative.mayDemandPermission point basis).established ∧
    isOpen ({alternative with specialGroundsJustifyExactlyThisDeviation := .unknown}.mayDemandPermission point basis) ∧
    (effectivePermission.requires point basis mon alternative.method).established ∧
    (regular.requires point basis mon alternative.method).established false ∧
    (alternative.mayDemandPermission point basis).established ∧
    ({alternative with applicant := "Andere Person"}.mayDemandPermission point basis).established false := by decide +kernel

theorem parent_designation_needs_unmarried_child_protection_and_the_whole_relevant_period :
    (parent.authorized point basis mon).established ∧
    ({parent with custody := .noPersonalCustody .no .yes}.mayChoose point basis).established false ∧
    isOpen ({parent with custody := .noPersonalCustody .yes .unknown}.mayChoose point basis) ∧
    ({parent with childWasUnmarriedAtDetermination := .no}.mayChoose point basis).established false ∧
    ({parent with lastDay := date 2026 6 26}.mayChoose point basis).established ∧
    ({parent with lastDay := date 2026 6 26}.authorized point basis mon).established false := by decide +kernel

theorem the_full_individually_established_rent_survives_the_recipient_in_the_same_month :
    (monthly.rentInAdvance point).established ∧
    (monthly.firstDueDay point ⟨point.context,mon.insideMonth,date 2026 6 1,.yes⟩ (fun _ => .top)).established ∧
    (monthly.firstDueDay point ⟨point.context,mon.insideMonth,date 2026 9 1,.yes⟩ (fun _ => .top)).established false ∧
    (monthly.fullAmountDespiteDeath point death (exactNat 55700)).established ∧
    (monthly.fullMonthDespiteDeath point {death with death.date := date 2026 7 1}).established false ∧
    (monthly.fullMonthDespiteDeath point {death with affected := "Andere Person"}).established false ∧
    isOpen ({monthly with fullMonthAmount := .unknown}.fullAmountDespiteDeath point death (exactNat 55700)) := by decide +kernel

theorem new_age_band_starts_before_the_birthday_and_only_a_minor_with_separate_household_qualifies :
    (minimum.withClaimBand point (bandIs .third)).established ∧
    ({minimum with calendar.month.insideMonth := date 2026 5 31}.withClaimBand point (bandIs .second)).established ∧
    ({minimum with calendar.birthday := date 2020 6 30}.withClaimBand point (bandIs .second)).established ∧
    ({minimum with calendar.birthday := date 2020 7 1}.withClaimBand point (bandIs .first)).established ∧
    ({minimum with calendar.birthday := date 2008 6 1}.withClaimBand point (bandIs .third)).established false ∧
    ({minimum with residence.separatelyConfirmedNoCommonHouseholdWithThisParent := .no}.withClaimBand point (bandIs .third)).established false ∧
    isOpen ({minimum with calendar.birthDateOfThisChildEstablished := .unknown}.withClaimBand point (bandIs .third)) := by decide +kernel

theorem truncation_precedes_rounding_and_unpinned_future_amount_stays_open :
    (percent.withTenths point (exactNat 1057)).established ∧
    (minimum.withPledgedAmount ordinance percent point (exactNat 691)).established ∧
    (minimum.withPledgedAmount ordinance almostOneHundred point (exactNat 653)).established ∧
    (minimum.withPledgedAmount ordinance almostOneHundred point (exactNat 654)).established false ∧
    isOpen ({minimum with calendar.month.insideMonth := date 2027 6 3}.withPledgedAmount ordinance percent point (exactNat 691)) := by decide +kernel

theorem the_six_published_amounts_agree_with_the_report_and_stated_age_factors :
    ([Band.first,.second,.third].all (fun a => ((annual 2025 6648).matchesOrdinance point a ordinance).established)) ∧
    ([Band.first,.second,.third].all (fun a => ((annual 2026 6696).matchesOrdinance point a ordinance).established)) ∧
    ((annual 2026 6648).matchesOrdinance point .first ordinance).established false ∧
    isOpen ((annual 2027 6696).matchesOrdinance point .third ordinance) ∧
    (canSetMinimumByOrdinance .justiceAndConsumerProtection).established ∧
    (consentNotRequired .justiceAndConsumerProtection).established ∧
    (consentNotRequired (.another "Landesministerium")).established false ∧
    isOpen seventhIssuer.canExerciseDelegatedPower ∧
    ({seventhIssuer with designatedMinistryRemainsCompetentForThisMatterAtIssue := .yes}.canExerciseDelegatedPower).established ∧
    regulationCycleYear 0 = 2016 ∧ regulationCycleYear 5 = 2026 := by decide +kernel

theorem each_cash_offset_respects_the_care_branch_and_the_non_joint_child_increment :
    (withCare.withResidual point (amountsAre 12000 43800)).established ∧
    ({withCare with allocation := .allOtherCases .yes}.withResidual point (amountsAre 24000 31800)).established ∧
    (withCare.withResidual point (amountsAre 13150 42650)).established false ∧
    isOpen ({withCare with allocation := .unknown}.withResidual point (amountsAre 12000 43800)) ∧
    ({withCare with legalNeedBeforeThisCredit.cents := 10000}.withResidual point (amountsAre 10000 0)).established := by decide +kernel

theorem recurring_replacement_counts_only_the_legally_excluded_portion :
    ({withCare with credit := .replacesKindergeld replacement}.withResidual point (amountsAre 6000 49800)).established ∧
    ({withCare with credit := .replacesKindergeld noExclusion}.withResidual point (amountsAre 6000 49800)).established false ∧
    isDisputed ({withCare with credit := .replacesKindergeld tooMuchReplacement}.withResidual point (amountsAre 6000 49800)) ∧
    isOpen ({withCare with credit := .replacesKindergeld missingExclusion}.withResidual point (amountsAre 6000 49800)) := by decide +kernel

private def result (id label : String) (ids : List String) (g : Guard) : Branch String :=
  ⟨id,ids,point.key.portion,label,g,none⟩
private def demo (id label : String) (findings : List (Branch String)) : PackageCase :=
  ⟨id,label,findings,some point.examinedAt,[],[]⟩

def cases : List PackageCase := [
  demo "1612-GELDRENTE-UND-GESTATTUNG" "Der rechtlich bestätigte Anspruch wird monatlich erfüllt. Ein besonderer Grund kann einen Antrag auf eine andere Leistungsart tragen. Die rechtlich erteilte Gestattung wird gesondert belegt." [
    result "geldrente" "Die konkret beurteilte Unterhaltspflicht wird als Geldrente erfüllt" [cashSource] (regular.requires point basis mon .periodicCash),
    result "antrag" "Pat darf aus dem konkret festgestellten besonderen Grund um Gestattung der anderen Leistungsart verlangen" [alternativeSource] (alternative.mayDemandPermission point basis),
    result "gestattung" "Die rechtlich erteilte Gestattung erfasst die konkret angebotene andere Leistung" [alternativeSource] (effectivePermission.requires point basis mon alternative.method),
    result "sachleistung-seit-gesetz" "Bereits die gesetzliche Grundform allein legt die konkret gewünschte Sachleistung fest" [cashSource] (regular.requires point basis mon alternative.method),
    result "grund-offen" "Der nicht abschließend ermittelte besondere Grund trägt das Verlangen auf Gestattung" [alternativeSource]
      ({alternative with specialGroundsJustifyExactlyThisDeviation := .unknown}.mayDemandPermission point basis)],
  demo "1612-BESTIMMUNG-HAUSHALT" "Der konkret verpflichtete Elternteil trifft für das unverheiratete minderjährige Kind im Voraus eine Bestimmung. Die Aufnahme in seinen Haushalt deckt in einer Variante den ganzen bestimmten Zeitraum." [
    result "bestimmung" "Art und Zeitraum des Unterhalts sind wirksam im Voraus bestimmt; die Belange des Kindes sind angemessen berücksichtigt"
      [parentSource] (parent.authorized point basis mon),
    result "keine-sorge-haushalt" "Die tatsächliche Haushaltsaufnahme deckt bei fehlender Personensorge den wirksam bestimmten Zeitraum"
      [householdSource] (parent.authorized point basis mon),
    result "keine-sorge-kein-haushalt" "Der Elternteil ohne Personensorge kann den ganzen Zeitraum auch ohne festgestellte Aufnahme des Kindes bestimmen"
      [householdSource] ({parent with custody := .noPersonalCustody .no .yes}.mayChoose point basis)],
  demo "1612-GANZER-STERBEMONAT" "Der feststehende Unterhalt beträgt im ausgewiesenen Monat 557 EUR in Geld. Die Leistungsmonat- und Sterbedaten betreffen genau die berechtigte Person." [
    result "monatlich-im-voraus" "Die Geldrente des konkret zugeordneten Monats ist im Voraus zu zahlen" [advanceSource] (monthly.rentInAdvance point),
    result "fremder-faelligkeitsmonat" "Ein ohne besondere Stundungsgrundlage dem September zugewiesener Termin gehört zur gesetzlichen Vorauszahlung für Juni"
      [advanceSource] (monthly.firstDueDay point ⟨point.context,mon.insideMonth,date 2026 9 1,.yes⟩ (fun _ => .top)),
    result "ganzer-monatsbetrag" "Der Verpflichtete schuldet trotz des Todes der berechtigten Person in diesem Monat die vollen 557 EUR"
      [deathMonthSource] (monthly.fullAmountDespiteDeath point death (exactNat 55700)),
    result "anderer-monat" "Der erst im Juli eingetretene Tod erzeugt die besondere Rechtsfolge gerade für den geprüften Sterbemonat Juni"
      [deathMonthSource] (monthly.fullMonthDespiteDeath point {death with death.date := date 2026 7 1})],
  demo "1612A-ALTER-GRENZEN-UND-PROZENTSATZ" "Janne lebt getrennt vom hier verpflichteten Elternteil und wird erst später im geprüften Juni zwölf Jahre alt. Die Quote und die Rechtslage für das Kind werden konkret zugeordnet." [
    result "bezifferung" "Janne kann den tabellarischen Mindestunterhalt als Grundlage eines Prozentsatzes im konkret geprüften Zeitraum verwenden"
      [requestSource] (minimum.withClaimBand point (fun _ => .top)),
    result "anfangsmonat" "Die höhere Stufe gilt schon ab dem Beginn des Monats der Vollendung des zwölften Lebensjahres"
      [advancedBandSource] (minimum.withClaimBand point (bandIs .third)),
    result "abschneiden" "Die Eingabe 105,789 Prozent ergibt ohne Aufrundung des Prozentsatzes 105,7 Prozent" [percentageSource] (percent.withTenths point (exactNat 1057)),
    result "runden" "653 EUR monatlicher Mindestunterhalt bei 105,7 Prozent ergibt auf volle Euro gerundet 691 EUR"
      [ceilSource] (minimum.withPledgedAmount ordinance percent point (exactNat 691)),
    result "gleicher-haushalt" "Das prozentuale Verlangen aus Abs. 1 setzt sich im geprüften Fall desselben Haushalts durch"
      [requestSource] ({minimum with residence.separatelyConfirmedNoCommonHouseholdWithThisParent := .no}.withClaimBand point (fun _ => .top)),
    result "kuenftiger-fassungsstand-offen" "Die geprüfte Quellenkette trägt für den beurteilten späteren Leistungsmonat bereits einen feststehenden Betrag"
      [delegationSource] ({minimum with calendar.month.insideMonth := date 2027 6 3}.withPledgedAmount ordinance percent point (exactNat 691))],
  demo "1612A-VERORDNUNG-SECHS-VERGLEICHE" "Für die Beträge der Mindestunterhaltsverordnung kommen die Jahreswerte von 6.648 EUR für 2025 und 6.696 EUR für 2026 aus dem 15. Existenzminimumbericht zum Einsatz. Verglichen werden sechs eingegrenzte Rechenwerte." [
    result "existenzminimum-jahresbezogen" "Das belegte sächliche Existenzminimum 2026 beträgt für die Rechnung 6.696 EUR im Jahr"
      [basisSource] ((annual 2026 6696).withBase point (exactNat 6696)),
    result "2025-erste-stufe" "2025 entsprechen die 482 EUR der ersten Stufe 87 Prozent des monatlichen Mindestbedarfs nach Aufrundung"
      [firstSource] ((annual 2025 6648).matchesOrdinance point .first ordinance),
    result "2025-zweite-stufe" "2025 entsprechen die 554 EUR der zweiten Stufe 100 Prozent des monatlichen Mindestbedarfs"
      [secondSource] ((annual 2025 6648).matchesOrdinance point .second ordinance),
    result "2025-dritte-stufe" "2025 entsprechen die 649 EUR der dritten Stufe 117 Prozent des monatlichen Mindestbedarfs nach Aufrundung"
      [thirdSource] ((annual 2025 6648).matchesOrdinance point .third ordinance),
    result "2026-erste-stufe" "2026 entsprechen die 486 EUR der ersten Stufe 87 Prozent des monatlichen Mindestbedarfs nach Aufrundung"
      [firstSource] ((annual 2026 6696).matchesOrdinance point .first ordinance),
    result "2026-zweite-stufe" "2026 entsprechen die 558 EUR der zweiten Stufe 100 Prozent des monatlichen Mindestbedarfs"
      [secondSource] ((annual 2026 6696).matchesOrdinance point .second ordinance),
    result "2026-dritte-stufe" "2026 entsprechen die 653 EUR der dritten Stufe 117 Prozent des monatlichen Mindestbedarfs nach Aufrundung"
      [thirdSource] ((annual 2026 6696).matchesOrdinance point .third ordinance),
    result "verordnungsermaechtigung" "Die bezeichnete Festsetzung durch Rechtsverordnung fällt unter die Zuständigkeit des gesetzlich benannten Ministeriums"
      [delegationSource] (canSetMinimumByOrdinance .justiceAndConsumerProtection),
    result "kompetenz-des-ausstellers" "Die ausgeübte Ermächtigung ist dem im November 2024 unter geändertem Namen ausstellenden Ministerium rechtlich zugeordnet"
      [delegationSource] seventhIssuer.canExerciseDelegatedPower,
    result "keine-zustimmung-noetig" "Diese Ermächtigung für die Festsetzung setzt keine Zustimmung des Bundesrats voraus"
      [consentSource] (consentNotRequired .justiceAndConsumerProtection)],
  demo "1612B-GELDANRECHNUNG-CARE" "Synthetischer Fall mit gesondert ausgewiesenem Kindergelderhöhungsbetrag für ein nicht gemeinschaftliches Kind. Die Rechnung prüft den Halb- und Vollabzug am konkret belegten anfänglichen Barbedarf von 558 EUR." [
    result "verwendung" "Das diesem Kind zugeordnete Kindergeld trägt bei der geprüften Betreuung zur Deckung des Barbedarfs bei"
      [benefitSource] (withCare.withResidual point (amountsAre 12000 43800)),
    result "haelftiger-abzug" "Die Hälfte des berücksichtigungsfähigen Grundbetrags von 240 EUR wird wegen zugeordneter Betreuung angerechnet"
      [halfSource,siblingSource] (withCare.withResidual point (amountsAre 12000 43800)),
    result "voller-abzug" "Bei rechtlich geprüfter Nichtanwendbarkeit der Betreuungsregel werden 240 EUR angerechnet"
      [fullSource] ({withCare with allocation := .allOtherCases .yes}.withResidual point (amountsAre 24000 31800)),
    result "barbedarfrest" "Der aus dem ursprünglichen Bedarf und dem zulässigen Abzug berechnete verbleibende Barbedarf beträgt 438 EUR"
      [deductionSource] (withCare.withResidual point (amountsAre 12000 43800)),
    result "erhoehung-unberechtigt" "Die Anrechnung umfasst ebenfalls die im Bescheid belegte Erhöhung wegen des weiteren nicht gemeinschaftlichen Kindes"
      [siblingSource] (withCare.withResidual point (amountsAre 13150 42650))],
  demo "1612C-KINDGELD-AUSSCHLUSS-TEILBETRAG" "Eine regelmäßig wiederkehrende fiktive Leistung von 140 EUR schließt Kindergeld für einen bezifferten Teil von 120 EUR aus. Die Varianten prüfen fehlenden und ungeklärten Ausschluss." [
    result "nur-zugeordneter-teil" "Bei berücksichtigter Betreuung werden 60 EUR des konkret zugeordneten Teils der Ersatzleistung angerechnet"
      [replacementSource] ({withCare with credit := .replacesKindergeld replacement}.withResidual point (amountsAre 6000 49800)),
    result "kein-kindergeldausschluss" "Der Ersatzleistungsabzug greift auch bei ausdrücklich fehlendem Kindergeldausschluss"
      [replacementSource] ({withCare with credit := .replacesKindergeld noExclusion}.withResidual point (amountsAre 6000 49800)),
    result "kindergeldausschluss-offen" "Der Ersatzleistungsabzug ist für den noch unbestimmten Umfang des Ausschlusses rechtlich bezifferbar"
      [replacementSource] ({withCare with credit := .replacesKindergeld missingExclusion}.withResidual point (amountsAre 6000 49800))]]

def package : Package := ⟨"maintenance-performance-and-minimum","Unterhaltsform, Mindestbeträge und Kindergeldanrechnung",cases⟩

end GermanLegalLean.BGB.MaintenancePerformanceCases
