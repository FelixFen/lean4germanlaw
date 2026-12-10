import GermanLegalLean.Statutes.BGB.TravelPrepaymentAndReturn
import GermanLegalLean.Statutes.BGB.PackageTravelUnilateralChangesCases
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.BGB.TravelProtectionCases

open EuropeanTravelInsolvency (Establishment ForeignSecurity)
open TravelPrepaymentAndReturn
open PackageTravelInsolvency (ProtectionAgreement Turnover)
open PackageTravelContractCases (rider tick event openIssue)
open PackageTravelUnilateralChangesCases (expedition booking delivery day)

private def insurance : PackageTravelInsolvency.Context := ⟨booking,expedition,.statutoryDate .yes⟩
private def endEvent := event "Pauschalreise abgeschlossen" (39 * day)
private def act (name : String) (when : Nat) (kind : ActKind) : Act :=
  ⟨rider.id,booking.organiser,expedition.traveller,event name when,kind,.unknown,.unknown⟩
private def requested := act "Vorauszahlung gefordert" 1600 (.requestingPayment .yes)
private def paid := act "Vorauszahlung angenommen" 1800 (.acceptingPayment .yes)
private def returnAgreed := act "Rückbeförderung vereinbart" (40 * day) (.arrangingReturn .yes)
private def afterCompletion := act "Zahlung nach Abschluss" (40 * day) (.acceptingPayment .yes)
private def atCompletion := act "Zahlung bei Zeitmarke der Beendigung" (39 * day) (.acceptingPayment .yes)
private def earlyDemand := {act "Frühe Forderung auf den zugeordneten Reisepreis" 100 (.requestingPayment .yes) with
  linkedBeforeConclusion := .yes}
private def earlyPayment := {act "Frühe Annahme auf denselben Reisepreis" 120 (.acceptingPayment .yes) with
  linkedBeforeConclusion := .yes}

private def place : Establishment :=
  ⟨rider.id,booking.organiser,"Geschäftsstelle F17","Frankreich",.anotherEuropeanUnionMember,.found rider.concluded.atTime,
    .yes,.yes,.yes,.yes⟩
private def french : ForeignSecurity := {
  establishment := place, traveller := expedition.traveller, provider := "Absicherung A8",
  document := "Sicherungsunterlage aus FR", managingState := "Frankreich",
  localNormSource := "im Modellfall separat bestätigte französische Umsetzung von Art. 17",
  provedInForceFrom := event "Ausländischer Insolvenzschutz ist geleistet" 400, ended := .found none,
  meetsTheImplementingProvisionsOfThatState := .yes,actuallyProtectsThisTravellerAndTrip := .yes,
  authority := .designated "Zuständige Stelle A9" }
private def norwegian : ForeignSecurity := {french with
  establishment.state := "Norwegen",
  establishment.relationship := .otherEuropeanEconomicAreaParty,
  managingState := "Norwegen",
  localNormSource := "im Modellfall separat bestätigte norwegische Umsetzung von Art. 17",
  authority := .noApplicableAuthority .yes }

private def domesticPolicy : ProtectionAgreement :=
  ⟨rider.id,booking.organiser,"Reisesicherungsfonds D2","Vertragsdokument D2",.fund .yes,
    event "Innerdeutsche Sicherung besteht" 360,.found none,.unknown,.yes,.yes⟩

private def annualTurnover : Turnover :=
  ⟨booking.organiser,event "Beendetes Geschäftsjahr" 5,.found (tick 6),.found (tick (366 * day)),
   .found 999_999_999,.yes,.yes⟩

private def contact (id : String) : Contact :=
  ⟨id,"Name von " ++ id,["Für diese Einrichtung tatsächlich erreichbarer Kontakt"],.yes⟩

private def disclosed (doc provider : String) (publicAuthority : Option Contact) : Disclosure :=
  ⟨doc,delivery ("Kontaktmitteilung " ++ doc) booking.organiser expedition.traveller 600 700,.unknown,
    contact provider,.found publicAuthority,.yes,.yes,.yes,.unknown⟩
private def domesticNotice := disclosed domesticPolicy.id domesticPolicy.provider none
private def foreignNotice := disclosed french.document french.provider (some (contact "Zuständige Stelle A9"))
private def domestic : DomesticOption := ⟨domesticPolicy,annualTurnover,.found (some domesticNotice),.unknown⟩
private def foreign : ForeignOption := ⟨french,.found (some foreignNotice)⟩
private def valid := (⟨insurance,.ended endEvent,.found (some domestic),.found none,.yes⟩ : TravelPrepaymentAndReturn.Case)
private def onlyForeign (e : ForeignOption) : TravelPrepaymentAndReturn.Case :=
  {valid with domestic := .found none,foreign := .found (some e)}
private def usingDomestic (entry : DomesticOption) : TravelPrepaymentAndReturn.Case :=
  {valid with domestic := .found (some entry)}
private def foreignWithoutAuthority : ForeignOption := {foreign with
  information := .found (some {foreignNotice with publicAuthority := .found none})}
private def expired : ForeignSecurity := {french with ended := .found (some (event "Ausländische Sicherheit beendet" 1500))}
private def noMatchingRoute := {valid with
  domestic := .found (some {domestic with information := .found none})
  foreign := .found (some {foreign with policy := expired}) }
private def lateNotice : Disclosure := {domesticNotice with
  declaration := delivery "Späte Schutzangaben" booking.organiser expedition.traveller 1650 1700}
private def sameTickNotice : Disclosure := {domesticNotice with
  declaration := delivery "Schutzangaben bei gleicher Zeitmarke" booking.organiser expedition.traveller 1500 1600}
private def timelyAtSharedTick : DomesticOption :=
  {domestic with information := .found (some {sameTickNotice with availableByActionAtSharedTick := .yes})}
private def otherProviderDisclosed : ForeignOption :=
  {foreign with information := .found (some {foreignNotice with institution := contact "Anderer unzugehöriger Absicherer"})}
private def identitySharedTiming : DomesticOption := {domestic with information := .found (some {sameTickNotice with
  declaration := delivery requested.occurrence.name booking.organiser expedition.traveller 1600 1600
  availableByActionAtSharedTick := .yes})}
private def purportedForeignAuthority := {foreign with policy.establishment.relationship := .germany}
private def checkedNorway : ForeignOption := ⟨norwegian,.found (some {foreignNotice with publicAuthority := .found none})⟩
private def domesticInsurance : DomesticOption := {domestic with policy.providerKind := .insurance .yes}
private def exactTurnover := {domesticInsurance with turnover.netCoveredTurnoverCents := .found 1_000_000_000}
private def earlyNotice : Disclosure := {domesticNotice with
  declaration := delivery "Die früh bereitgestellte Schutzunterrichtung" booking.organiser expedition.traveller 65 80}
private def alreadyProtected : DomesticOption := {domestic with
  policy.operativeFrom := event "Bereits vor förmlichem Abschluss geleisteter Schutz" 40
  information := .found (some earlyNotice)}
private def domesticSameMarker : DomesticOption := {domestic with
  policy.operativeFrom := event "Beginn innerstaatlichen Schutzes bei der Preisforderung" 1600}
private def domesticAliased : DomesticOption := {domestic with
  policy.operativeFrom := event requested.occurrence.name 400}
private def foreignAliased : ForeignOption := {foreign with
  policy.provedInForceFrom := event requested.occurrence.name 400}

set_option maxRecDepth 17000
set_option maxHeartbeats 45000000

theorem establishment_and_security_are_linked_to_the_other_state_at_conclusion :
    (french.inForceAt booking expedition requested.occurrence.atTime).established ∧
    (norwegian.inForceAt booking expedition requested.occurrence.atTime).established ∧
    ({french with establishment.relationship := .germany}.inForceAt booking expedition requested.occurrence.atTime).established false ∧
    ({french with establishment.relationship := .outsideTheseStates}.inForceAt booking expedition requested.occurrence.atTime).established false ∧
    ({french with establishment.businessIsOperatedIndefinitely := .no}.inForceAt booking expedition requested.occurrence.atTime).established false ∧
    ({french with establishment.fromThisFixedFacility := .no}.inForceAt booking expedition requested.occurrence.atTime).established false ∧
    ({french with managingState := "Anderer EWR-Staat"}.inForceAt booking expedition requested.occurrence.atTime).established false ∧
    openIssue ({french with establishment.atConclusion := .found (tick 211)}.inForceAt booking expedition requested.occurrence.atTime) ∧
    openIssue ({french with meetsTheImplementingProvisionsOfThatState := .unknown}.inForceAt booking expedition requested.occurrence.atTime) :=
  by decide +kernel

theorem return_arrangement_and_both_price_acts_have_their_own_temporal_scope :
    (valid.permittedUnderSection651t requested).established ∧
    (valid.permittedUnderSection651t paid).established ∧
    (valid.permittedUnderSection651t returnAgreed).established ∧
    (valid.permittedUnderSection651t afterCompletion).established false ∧
    (valid.prohibitedUnderSection651t afterCompletion).established false ∧
    (valid.permittedUnderSection651t {paid with kind := .acceptingPayment .no}).established false ∧
    openIssue (valid.permittedUnderSection651t atCompletion) ∧
    (valid.permittedUnderSection651t {atCompletion with occursBeforeCompletionAtSharedTick := .yes}).established :=
  by decide +kernel

theorem only_the_cover_in_force_at_the_specific_event_qualifies :
    (valid.protectedAt requested).established ∧
    ((onlyForeign foreign).protectedAt requested).established ∧
    ((onlyForeign {foreign with policy := expired}).prohibitedUnderSection651t requested).established ∧
    ((usingDomestic domesticInsurance).protectedAt requested).established ∧
    ((usingDomestic exactTurnover).prohibitedUnderSection651t requested).established ∧
    ((usingDomestic {domestic with policy.ended := .found (some (event "Fondsschutz abgelaufen" 1200))}).prohibitedUnderSection651t requested).established ∧
    openIssue ({valid with domestic := .unknown}.prohibitedUnderSection651t requested) :=
  by decide +kernel

theorem precontract_price_actions_and_shared_coverage_markers_use_affirmative_chronology :
    ((usingDomestic alreadyProtected).permittedUnderSection651t earlyDemand).established ∧
    ((usingDomestic alreadyProtected).permittedUnderSection651t earlyPayment).established ∧
    ({valid with domestic := .found none}.prohibitedUnderSection651t earlyPayment).established ∧
    openIssue ((usingDomestic alreadyProtected).permittedUnderSection651t {earlyPayment with linkedBeforeConclusion := .unknown}) ∧
    openIssue ((usingDomestic domesticSameMarker).permittedUnderSection651t requested) ∧
    ((usingDomestic {domesticSameMarker with coverAlreadyEffectiveAtSharedBeginning := .yes}).permittedUnderSection651t requested).established ∧
    ((usingDomestic domesticAliased).permittedUnderSection651t requested).gaps.any (·.evidence == .disputed) ∧
    ((onlyForeign foreignAliased).permittedUnderSection651t requested).gaps.any (·.evidence == .disputed) :=
  by decide +kernel

theorem named_provider_and_required_foreign_authority_are_both_needed :
    ((onlyForeign foreign).permittedUnderSection651t requested).established ∧
    ((onlyForeign foreignWithoutAuthority).protectedAt requested).established ∧
    ((onlyForeign foreignWithoutAuthority).prohibitedUnderSection651t requested).established ∧
    ((onlyForeign checkedNorway).permittedUnderSection651t requested).established ∧
    openIssue ((onlyForeign {foreign with policy.authority := .unknown}).permittedUnderSection651t requested) ∧
    openIssue ((onlyForeign otherProviderDisclosed).permittedUnderSection651t requested) ∧
    ((onlyForeign purportedForeignAuthority).informationForAct requested).established false ∧
    ((usingDomestic {domestic with information := .found (some {domesticNotice with prominent := .no})}).prohibitedUnderSection651t requested).established :=
  by decide +kernel

theorem disclosure_must_already_be_available_for_the_action :
    ((usingDomestic {domestic with information := .found (some lateNotice)}).prohibitedUnderSection651t requested).established ∧
    ((usingDomestic {domestic with information := .found (some lateNotice)}).permittedUnderSection651t paid).established ∧
    openIssue ((usingDomestic {domestic with information := .found (some sameTickNotice)}).permittedUnderSection651t requested) ∧
    ((usingDomestic identitySharedTiming).permittedUnderSection651t requested).gaps.any (·.evidence == .disputed) ∧
    ((usingDomestic timelyAtSharedTick).permittedUnderSection651t requested).established :=
  by decide +kernel

theorem protection_and_disclosure_from_different_paths_cannot_be_combined :
    (noMatchingRoute.protectedAt requested).established ∧
    (noMatchingRoute.informationForAct requested).established ∧
    (noMatchingRoute.permittedUnderSection651t requested).established false ∧
    (noMatchingRoute.prohibitedUnderSection651t requested).established &&
    openIssue ({noMatchingRoute with domestic := .unknown}.permittedUnderSection651t requested) :=
  by decide +kernel

private def finding (a : Act) (id source effect : String) (g : Guard) : Branch String :=
  ⟨id,[source],a.contract,effect,g,if g.established then some a.occurrence.atTime else none⟩

private def protectionCase (id description : String) (s : ForeignSecurity) : PackageCase :=
  ⟨"651s-" ++ id,description,[
    finding requested "other-eea-establishment" EuropeanTravelInsolvency.source
      "Veranstalter hatte beim Vertragsschluss die einschlägige Niederlassung in einem anderen EU- oder EWR-Staat."
      (s.establishment.inOtherEeaState booking expedition),
    finding requested "foreign-protection-satisfies-duty" EuropeanTravelInsolvency.source
      "Die für diesen Reisenden tatsächlich geleistete Sicherheit entspricht den rechtlich zugeordneten Umsetzungsvorschriften dieses Staats."
      (s.inForceAt booking expedition requested.occurrence.atTime)
  ],some expedition.asOf,[],[]⟩

private def prepaymentCase (id description : String) (c : TravelPrepaymentAndReturn.Case) (a : Act) : PackageCase :=
  ⟨"651t-" ++ id,description,[
    finding a "arrangement-or-precompletion-price-act" measureSource
      "Der Vorgang fällt in den geprüften Anwendungsbereich der Rückbeförderungsvereinbarung oder Preiszahlung vor Reiseende."
      (a.inScope c.context c.completion c.currentVersionApplies),
    finding a "effective-protection" coverSource
      "Für den Vorgang ist mindestens ein passender innerstaatlicher oder ausländischer Insolvenzschutz festgestellt."
      (c.protectedAt a),
    finding a "necessary-contact-information" informationSource
      "Die einschlägigen Angaben zum Absicherer, zur Einrichtung und gegebenenfalls zur zuständigen Behörde waren für eine zugeordnete Sicherung bereits rechtlich ausreichend bereitgestellt."
      (c.informationForAct a),
    finding a "permitted-under-651t" measureSource
      "Im geprüften Anwendungsbereich lässt § 651t den Vorgang nach den Voraussetzungen derselben Sicherung zu."
      (c.permittedUnderSection651t a),
    finding a "prohibited-under-651t" measureSource
      "Im geprüften Anwendungsbereich ist der Vorgang wegen einer belegten fehlenden Voraussetzung untersagt."
      (c.prohibitedUnderSection651t a)
  ],some c.context.trip.asOf,[],[]⟩

def package : Package := ⟨"travel-protection-and-prepayment",
  "Ausländischer Insolvenzschutz, Rückbeförderung und Vorauszahlung nach §§ 651s–651t BGB",[
    protectionCase "OTHER-EU-MEMBER" "Ein in Frankreich tatsächlich niedergelassener Veranstalter weist eine für den Reisenden geleistete, im Modellfall als konform belegte Absicherung nach."
      french,
    protectionCase "OTHER-EEA-STATE" "Der Modellfall prüft die tatsächlich betriebene Niederlassung und den gesondert als gesetzeskonform vorgegebenen Insolvenzschutz in Norwegen."
      norwegian,
    protectionCase "DOMESTIC-ESTABLISHMENT" "Die rechtlich festgestellte Niederlassung befindet sich in Deutschland."
      {french with establishment.relationship := .germany,establishment.state := "Deutschland",managingState := "Deutschland"},
    protectionCase "OUTSIDE-EEA" "Die maßgebliche Niederlassung befindet sich außerhalb der EU und des EWR."
      {french with establishment.relationship := .outsideTheseStates,establishment.state := "Kanada",managingState := "Kanada"},
    protectionCase "TEMPORARY-OFFICE" "Die Tätigkeit wird in der räumlich konkreten Einrichtung nur für einen im Voraus begrenzten Zeitraum ausgeübt."
      {french with establishment.businessIsOperatedIndefinitely := .no},
    protectionCase "NO-FIXED-FACILITY" "Der örtliche Raum bietet keine feste Einrichtung, von der aus der Veranstalter seine Tätigkeit tatsächlich ausübt."
      {french with establishment.fromThisFixedFacility := .no},
    protectionCase "WRONG-STATE-LAW" "Die Sicherung stützt sich auf die Umsetzungsvorschriften eines anderen Staats als des Staats der nachgewiesenen Niederlassung."
      {french with managingState := "Ein anderer EWR-Staat"},
    protectionCase "COMPLIANCE-WITH-FOREIGN-LAW-OPEN" "Die Sicherheit ist tatsächlich geleistet. Ihre Übereinstimmung mit der durch Art. 17 bestimmten Umsetzung bleibt offen."
      {french with meetsTheImplementingProvisionsOfThatState := .unknown},
    protectionCase "FOREIGN-COVER-ENDED" "Die Absicherung des konkret bezeichneten Reisevertrags war beim geprüften Vorgang bereits beendet."
      expired,
    prepaymentCase "DOMESTIC-REQUEST" "Der Veranstalter verlangt eine Zahlung vor Reiseende. Der richtige Absicherer und die bereitgestellten Angaben sind belegt."
      valid requested,
    prepaymentCase "DOMESTIC-ACCEPTANCE" "Der Veranstalter nimmt eine Reisepreiszahlung vor der Beendigung der Pauschalreise an."
      valid paid,
    prepaymentCase "EARLY-DEMAND-BEFORE-FORMAL-CONCLUSION" "Der Veranstalter fordert schon vor dem förmlichen Abschluss eine früh eindeutig dem späteren Vertrag zugeordnete Anzahlung."
      (usingDomestic alreadyProtected) earlyDemand,
    prepaymentCase "EARLY-ACCEPTANCE-WITHOUT-COVER" "Vor dem förmlichen Abschluss wird tatsächlich eine eindeutig zugeordnete Anzahlung angenommen. Eine Absicherung fehlt nach vollständiger Prüfung."
      {valid with domestic := .found none} earlyPayment,
    prepaymentCase "EARLY-LINK-OPEN" "Eine Anzahlung geht vor Abschluss ein. Ob sie bereits auf den konkret später vereinbarten Reisepreis erfolgte, bleibt offen."
      (usingDomestic alreadyProtected) {earlyPayment with linkedBeforeConclusion := .unknown},
    prepaymentCase "RETURN-AFTER-TRIP" "Der Veranstalter vereinbart die Rückbeförderung nach Reiseende. Die Prüfung betrifft die Vereinbarung selbst."
      valid returnAgreed,
    prepaymentCase "AFTER-COMPLETION" "Der Veranstalter nimmt eine Reisepreiszahlung erst nach nachgewiesener Beendigung an."
      valid afterCompletion,
    prepaymentCase "AT-COMPLETION-OPEN" "Zahlungsannahme und Reisebeendigung haben dieselbe Zeitmarke. Die Reihenfolge ist ungeklärt."
      valid atCompletion,
    prepaymentCase "THRESHOLD-EQUAL" "Bei einer Versicherung statt Fonds erreicht der geprüfte Nettoumsatz genau zehn Millionen Euro."
      (usingDomestic exactTurnover) requested,
    prepaymentCase "NO-COVER" "Keine der in § 651t Nr. 1 genannten Absicherungen ist nach vollständiger Sachprüfung vorhanden."
      {valid with domestic := .found none} requested,
    prepaymentCase "INSURANCE-UNKNOWN" "Ob ein wirksamer Schutz besteht, bleibt bei nur teilweise vorhandenen Unterlagen offen."
      {valid with domestic := .unknown} requested,
    prepaymentCase "DOMESTIC-COVER-START-SHARED-MARKER" "Innerstaatlicher Deckungsbeginn und Zahlungsforderung sind auf dieselbe Marke datiert. Ihr rechtlich maßgebliches Verhältnis bleibt offen."
      (usingDomestic domesticSameMarker) requested,
    prepaymentCase "DOMESTIC-START-ID-DISPUTED" "Die positive Akte weist der Zahlungsforderung und dem Deckungsbeginn dieselbe Kennung mit unterschiedlichen Zeiten zu."
      (usingDomestic domesticAliased) requested,
    prepaymentCase "FOREIGN-START-ID-DISPUTED" "Die positive Akte weist der Zahlungsforderung und dem ausländischen Deckungsbeginn dieselbe Kennung mit unterschiedlichen Zeiten zu."
      (onlyForeign foreignAliased) requested,
    prepaymentCase "MISSING-PROMINENCE" "Die richtige Absicherung ist vorhanden, aber die erforderlichen Angaben sind nicht hervorgehoben."
      (usingDomestic {domestic with information := .found (some {domesticNotice with prominent := .no})}) requested,
    prepaymentCase "FOREIGN-DESIGNATED-AUTHORITY" "Für den einzelfallbezogenen ausländischen Schutz sind auch die Daten der benannten zuständigen Stelle rechtzeitig und vollständig bereitgestellt."
      (onlyForeign foreign) requested,
    prepaymentCase "FOREIGN-AUTHORITY-MISSING" "Die im Fall erforderlichen Angaben zur zuständigen ausländischen Behörde fehlen nach vollständiger Prüfung."
      (onlyForeign foreignWithoutAuthority) requested,
    prepaymentCase "FOREIGN-NO-APPLICABLE-AUTHORITY" "Im modellierten Fall bestimmt der andere Staat keine für diese Sicherung zu benennende Behörde."
      (onlyForeign checkedNorway) requested,
    prepaymentCase "FOREIGN-DISCLOSURE-WRONG-REGIME" "Die angeblich ausländische Akte weist für den Veranstalter nur eine inländische Niederlassung aus."
      (onlyForeign purportedForeignAuthority) requested,
    prepaymentCase "MIXED-COVER-AND-INFORMATION" "Eine gültige Absicherung ist nachgewiesen. Die vorgelegten Angaben betreffen nur eine andere, bereits beendete Sicherung."
      noMatchingRoute requested,
    prepaymentCase "LATE-DISCLOSURE" "Die volle Kontaktinformation erreicht den Reisenden erst nach der Zahlungsforderung und noch vor der Annahme."
      (usingDomestic {domestic with information := .found (some lateNotice)}) requested,
    prepaymentCase "VALID-AT-LATER-ACCEPTANCE" "Derselbe Reisende hat inzwischen die erforderlichen Angaben. Geprüft wird die spätere Annahme."
      (usingDomestic {domestic with information := .found (some lateNotice)}) paid,
    prepaymentCase "DISCLOSURE-SHARED-TICK" "Kontaktangaben und Zahlungsforderung haben dieselbe Zeitmarke. Die rechtliche Reihenfolge bleibt offen."
      (usingDomestic {domestic with information := .found (some sameTickNotice)}) requested,
    prepaymentCase "DISCLOSURE-ALIAS" "Kontaktmitteilung und Zahlungsforderung haben dieselbe Ereigniskennung und Zeitmarke. Die Akte bezeichnet die Mitteilung zugleich als vorher erfolgt."
      (usingDomestic identitySharedTiming) requested
  ]⟩

end GermanLegalLean.BGB.TravelProtectionCases
