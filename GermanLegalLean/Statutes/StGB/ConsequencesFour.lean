import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.ConsequencesFour

open BGB (Branch Package PackageCase)

abbrev s71_1 := "stgb.71.1.1.court-may-order-hospital-or-addiction-treatment-independently-if-trial-is-impossible"
abbrev s71_2 := "stgb.71.2.1.same-for-withdrawal-of-the-licence-and-the-occupational-ban"
abbrev s72_1s1 := "stgb.72.1.1.only-the-measures-needed-for-the-purpose-are-ordered"
abbrev s72_1s2 := "stgb.72.1.2.preference-for-the-measure-burdening-the-offender-least"
abbrev s72_2 := "stgb.72.2.1.otherwise-the-measures-are-ordered-side-by-side"
abbrev s72_3s1 := "stgb.72.3.1.court-fixes-the-order-of-enforcement-of-custodial-measures"
abbrev s72_3s2 := "stgb.72.3.2.court-orders-the-next-measure-before-the-end-of-the-previous-one"
abbrev s72_3s3 := "stgb.72.3.3.section-67c-paragraph-2-sentences-4-and-5-apply"
abbrev s73d_1s1 := "stgb.73d.1.1.expenses-of-the-offender-are-deducted-from-the-value-obtained"
abbrev s73d_1s2 := "stgb.73d.1.2.expenses-for-the-offence-are-disregarded-unless-owed-to-the-victim"
abbrev s73d_2 := "stgb.73d.2.1.extent-and-value-and-expenses-may-be-estimated"
abbrev s73e_1s1 := "stgb.73e.1.1.confiscation-is-excluded-where-the-victims-claim-has-expired"
abbrev s73e_1s2 := "stgb.73e.1.2.not-for-claims-that-expired-by-limitation"
abbrev s73e_2 := "stgb.73e.2.1.third-party-confiscation-excluded-where-the-value-is-gone"
abbrev s75_1s1 := "stgb.75.1.1.ownership-passes-on-finality-if-the-object-belongs-to-the-affected-or-was-knowingly-provided"
abbrev s75_1n1 := "stgb.75.1.1.1.the-object-belongs-to-the-person-affected-by-the-order"
abbrev s75_1n2 := "stgb.75.1.1.2.the-object-belongs-to-another-who-provided-it-knowingly"
abbrev s75_1s2 := "stgb.75.1.2.in-other-cases-ownership-passes-after-six-months-unless-the-right-is-registered"
abbrev s75_2s1 := "stgb.75.2.1.third-party-rights-remain-otherwise"
abbrev s75_2s2 := "stgb.75.2.2.court-orders-the-expiry-of-third-party-rights-in-the-cases-of-section-74b"
abbrev s75_2s3 := "stgb.75.2.3.court-may-order-the-expiry-of-third-party-rights-in-the-cases-of-sections-74-and-74a"
abbrev s75_2n1 := "stgb.75.2.3.1.third-party-contributed-at-least-recklessly"
abbrev s75_2n2 := "stgb.75.2.3.2.third-party-acquired-the-right-reprehensibly"
abbrev s75_3 := "stgb.75.3.1.order-acts-as-a-prohibition-on-disposal-until-the-transfer"
abbrev s75_4 := "stgb.75.4.1.section-91-of-the-insolvency-code-does-not-apply-in-the-cases-of-section-111d"
abbrev s76_1 := "stgb.76.1.court-may-order-confiscation-of-the-value-afterwards"
abbrev s76a_1s1 := "stgb.76a.1.1.court-orders-independent-confiscation-if-no-person-can-be-prosecuted"
abbrev s76a_1s2 := "stgb.76a.1.2.court-may-order-independent-confiscation-where-it-is-permitted"
abbrev s76a_1s3 := "stgb.76a.1.3.no-order-without-motion-or-after-a-final-decision"
abbrev s76a_2s1 := "stgb.76a.2.1.independent-confiscation-of-proceeds-even-if-prosecution-is-time-barred"
abbrev s76a_2s2 := "stgb.76a.2.2.same-for-security-confiscation-and-unusability-even-if-time-barred"
abbrev s76a_3 := "stgb.76a.3.1.paragraph-1-also-applies-if-the-court-dispenses-with-punishment-or-the-case-is-dropped"
abbrev s76a_4s1 := "stgb.76a.4.1.seized-objects-in-listed-offences-should-be-confiscated-independently"
abbrev s76a_4s2 := "stgb.76a.4.2.ownership-passes-on-finality-and-section-75-paragraph-3-applies"
abbrev s76a_4s3 := "stgb.76a.4.3.the-offences-of-sentence-one-are-those-of-the-catalogue"
abbrev s76b_1s1 := "stgb.76b.1.1.extended-and-independent-confiscation-of-proceeds-are-time-barred-after-thirty-years"
abbrev s76b_1s2 := "stgb.76b.1.2.limitation-starts-with-the-end-of-the-offence"
abbrev s76b_1s3 := "stgb.76b.1.3.sections-78b-and-78c-apply-accordingly"
abbrev s76b_2 := "stgb.76b.2.1.no-limitation-for-the-offences-of-section-78-paragraph-2-and-the-code-of-crimes-against-international-law"

structure Act where
  actor : String
  -- § 71
  psych : Evidence := .unknown
  addiction : Evidence := .unknown
  licence : Evidence := .unknown
  ban : Evidence := .unknown
  incapable : Evidence := .unknown
  unfitForTrial : Evidence := .unknown
  infeasible : Evidence := .unknown
  -- § 72
  measuresMet : Nat := 0
  purposeByFewer : Evidence := .unknown
  suitableMeasures : Nat := 0
  otherByLaw : Evidence := .unknown
  custodialMeasures : Nat := 0
  endOfEnforcement : Evidence := .unknown
  purposeRequires : Evidence := .unknown
  -- § 73d
  determination : Evidence := .unknown
  acquired : Nat := 0
  expenses : Nat := 0
  deducted : Nat := 0
  netValue : Nat := 0
  offenceExpenses : Nat := 0
  victimObligation : Evidence := .unknown
  estimated : Evidence := .unknown
  -- § 73e
  proceeds73 : Evidence := .unknown
  claimExpired : Evidence := .unknown
  byLimitation : Evidence := .unknown
  excluded : Nat := 0
  expiredAmount : Nat := 0
  case73b : Evidence := .unknown
  valueGone : Evidence := .unknown
  knew : Evidence := .unknown
  reckless : Evidence := .unknown
  -- § 75
  ordered : Evidence := .unknown
  final : Evidence := .unknown
  belongs : Evidence := .unknown
  provided : Evidence := .unknown
  noticeMonths : Nat := 0
  registered : Evidence := .unknown
  thirdRight : Evidence := .unknown
  extinguished : Evidence := .unknown
  case74b : Evidence := .unknown
  case74 : Evidence := .unknown
  contributed : Evidence := .unknown
  wrongful : Evidence := .unknown
  transferred : Evidence := .unknown
  case111d : Evidence := .unknown
  -- § 76
  objectOrder : Evidence := .unknown
  insufficient : Evidence := .unknown
  notEnforceable : Evidence := .unknown
  laterReason : Evidence := .unknown
  afterOrder : Evidence := .unknown
  -- § 76a
  noPerson : Evidence := .unknown
  otherPrereqs : Evidence := .unknown
  obligatory : Evidence := .unknown
  permitted : Evidence := .unknown
  missingMotion : Evidence := .unknown
  finalDecision : Evidence := .unknown
  proceedsPrereqs : Evidence := .unknown
  securityPrereqs : Evidence := .unknown
  barred : Evidence := .unknown
  dispensed : Evidence := .unknown
  dropped : Evidence := .unknown
  seized : Evidence := .unknown
  listed : Evidence := .unknown
  unlawfulOrigin : Evidence := .unknown
  affectedNotProsecutable : Evidence := .unknown
  orderedUnder4 : Evidence := .unknown
  -- § 76b
  kind : Evidence := .unknown
  runningYears : Nat := 0
  startDay : Nat := 0
  offenceEndDay : Nat := 0
  obtained : Evidence := .unknown
  rests : Evidence := .unknown
  interrupted : Evidence := .unknown
  case78 : Evidence := .unknown
  caseVStGB : Evidence := .unknown
  deriving Repr

private def f (label : String) (e : Evidence) (src : String) : Guard := Guard.fact label e [src]

/-! ## §§ 71, 72 -/

def Act.base71 (h : Act) (s : String) : Guard := .all [
  .any [f "Schuldunfähigkeit des Täters" h.incapable s, f "Verhandlungsunfähigkeit des Täters" h.unfitForTrial s],
  f "Das Strafverfahren ist deshalb undurchführbar" h.infeasible s]
def Act.p71_1 (h : Act) (s : String) : Guard := .all [
  .any [f "Unterbringung in einem psychiatrischen Krankenhaus" h.psych s, f "Unterbringung in einer Entziehungsanstalt" h.addiction s],
  h.base71 s]
def Act.p71_2 (h : Act) (s : String) : Guard := .all [
  .any [f "Entziehung der Fahrerlaubnis" h.licence s, f "Berufsverbot" h.ban s],
  h.base71 s]

def Act.multi72 (h : Act) (s : String) : Guard := .all [
  .check "Die Voraussetzungen mehrerer Maßregeln sind erfüllt" (2 ≤ h.measuresMet),
  f "Der erstrebte Zweck ist durch einzelne von ihnen zu erreichen" h.purposeByFewer s]
def Act.p72_1s1 (h : Act) (s : String) : Guard := h.multi72 s
def Act.p72_1s2 (h : Act) (s : String) : Guard := .all [h.multi72 s,
  .check "Mehrere Maßregeln sind geeignet" (2 ≤ h.suitableMeasures)]
def Act.p72_2 (h : Act) (s : String) : Guard := .all [
  .check "Die Voraussetzungen mehrerer Maßregeln sind erfüllt" (2 ≤ h.measuresMet),
  .neg (f "Der Zweck ist durch einzelne Maßregeln zu erreichen" h.purposeByFewer s),
  .neg (f "Das Gesetz bestimmt etwas anderes" h.otherByLaw s)]
def Act.multi72c (h : Act) (s : String) : Guard :=
  .check "Mehrere freiheitsentziehende Maßregeln werden angeordnet" (2 ≤ h.custodialMeasures)
def Act.p72_3s1 (h : Act) (s : String) : Guard := h.multi72c s
def Act.next72 (h : Act) (s : String) : Guard := .all [h.multi72c s,
  f "Es ist vor dem Ende des Vollzugs einer Maßregel" h.endOfEnforcement s,
  f "Der Zweck der nächsten Maßregel erfordert die Unterbringung noch" h.purposeRequires s]
def Act.p72_3s2 (h : Act) (s : String) : Guard := h.next72 s
def Act.p72_3s3 (h : Act) (s : String) : Guard := h.next72 s

/-! ## §§ 73d, 73e -/

def Act.p73d_1s1 (h : Act) (s : String) : Guard := .all [
  f "Der Wert des Erlangten wird bestimmt" h.determination s,
  .check "Wert nach Abzug zuzüglich abgezogener Aufwendungen ist der erlangte Wert" (h.netValue + h.deducted == h.acquired),
  .check "Es sind nur tatsächliche Aufwendungen abgezogen" (h.deducted ≤ h.expenses)]
def Act.p73d_1s2 (h : Act) (s : String) : Guard := .all [
  f "Der Wert des Erlangten wird bestimmt" h.determination s,
  .check "Es sind Aufwendungen für die Tat oder ihre Vorbereitung angefallen" (0 < h.offenceExpenses),
  .neg (f "Es handelt sich um Leistungen zur Erfüllung einer Verbindlichkeit gegenüber dem Verletzten" h.victimObligation s),
  .check "Die Tataufwendungen sind nicht abgezogen" (h.deducted + h.offenceExpenses ≤ h.expenses)]
def Act.p73d_2 (h : Act) (s : String) : Guard := .all [
  f "Der Wert des Erlangten wird bestimmt" h.determination s,
  f "Umfang, Wert oder abzuziehende Aufwendungen werden geschätzt" h.estimated s]

def Act.claim73e (h : Act) (s : String) : Guard := .all [
  f "Die Einziehung nach den §§ 73 bis 73c steht in Rede" h.proceeds73 s,
  f "Der Anspruch des Verletzten auf Rückgewähr oder Wertersatz ist erloschen" h.claimExpired s]
def Act.p73e_1s1 (h : Act) (s : String) : Guard := .all [h.claim73e s,
  .neg (f "Der Anspruch ist durch Verjährung erloschen" h.byLimitation s),
  .check "Der Ausschluss reicht nur so weit wie der Anspruch erloschen ist" (h.excluded ≤ h.expiredAmount)]
def Act.p73e_1s2 (h : Act) (s : String) : Guard := .all [h.claim73e s,
  f "Der Anspruch ist durch Verjährung erloschen" h.byLimitation s]
def Act.p73e_2 (h : Act) (s : String) : Guard := .all [
  f "Es liegt ein Fall des § 73b, auch in Verbindung mit § 73c, vor" h.case73b s,
  f "Der Wert des Erlangten ist zur Zeit der Anordnung nicht mehr im Vermögen vorhanden" h.valueGone s,
  .neg (f "Dem Betroffenen waren die Umstände beim Wegfall der Bereicherung bekannt" h.knew s),
  .neg (f "Die Umstände waren infolge Leichtfertigkeit unbekannt" h.reckless s)]

/-! ## § 75 -/

def Act.ord75 (h : Act) (s : String) : Guard := .all [
  f "Die Einziehung eines Gegenstandes wird angeordnet" h.ordered s,
  f "Die Entscheidung ist rechtskräftig" h.final s]
def Act.p75_1n1 (h : Act) (s : String) : Guard := .all [h.ord75 s,
  f "Der Gegenstand gehört dem von der Anordnung Betroffenen zu dieser Zeit" h.belongs s]
def Act.p75_1n2 (h : Act) (s : String) : Guard := .all [h.ord75 s,
  f "Der Gegenstand gehört einem anderen, der ihn in Kenntnis der Tatumstände gewährt hat" h.provided s]
def Act.p75_1s1 (h : Act) (s : String) : Guard := .any [h.p75_1n1 s, h.p75_1n2 s]
def Act.p75_1s2 (h : Act) (s : String) : Guard := .all [
  f "Die Einziehung eines Gegenstandes wird angeordnet" h.ordered s,
  .neg (f "Der Gegenstand gehört dem Betroffenen" h.belongs s),
  .neg (f "Der Gegenstand wurde in Kenntnis der Tatumstände gewährt" h.provided s),
  .check "Seit der Mitteilung der Rechtskraft sind sechs Monate abgelaufen" (6 ≤ h.noticeMonths),
  .neg (f "Der Berechtigte hat sein Recht vorher bei der Vollstreckungsbehörde angemeldet" h.registered s)]
def Act.p75_2s1 (h : Act) (s : String) : Guard := .all [h.ord75 s,
  f "Ein Recht Dritter an dem Gegenstand besteht" h.thirdRight s,
  .neg (f "Ein Fall des § 74b liegt vor" h.case74b s),
  .neg (f "Das Erlöschen des Rechts ist angeordnet" h.extinguished s)]
def Act.p75_2s2 (h : Act) (s : String) : Guard := .all [h.ord75 s,
  f "Ein Recht Dritter an dem Gegenstand besteht" h.thirdRight s,
  f "Ein Fall des § 74b liegt vor" h.case74b s]
def Act.base75 (h : Act) (s : String) : Guard := .all [h.ord75 s,
  f "Ein Recht Dritter an dem Gegenstand besteht" h.thirdRight s,
  f "Es liegt ein Fall der §§ 74 oder 74a vor" h.case74 s]
def Act.p75_2n1 (h : Act) (s : String) : Guard := .all [h.base75 s,
  f "Der Dritte hat wenigstens leichtfertig dazu beigetragen, dass der Gegenstand Tatmittel oder Tatobjekt war" h.contributed s]
def Act.p75_2n2 (h : Act) (s : String) : Guard := .all [h.base75 s,
  f "Der Dritte hat das Recht in Kenntnis der Umstände in verwerflicher Weise erworben" h.wrongful s]
def Act.p75_2s3 (h : Act) (s : String) : Guard := .any [h.p75_2n1 s, h.p75_2n2 s]
def Act.p75_3 (h : Act) (s : String) : Guard := .all [
  f "Die Einziehung oder ihr Vorbehalt ist angeordnet" h.ordered s,
  .neg (f "Das Eigentum oder Recht ist schon auf den Staat übergegangen" h.transferred s)]
def Act.p75_4 (h : Act) (s : String) : Guard :=
  f "Es liegt ein Fall des § 111d Abs. 1 Satz 2 StPO vor" h.case111d s

/-! ## §§ 76, 76a -/

def Act.p76_1 (h : Act) (s : String) : Guard := .all [
  f "Die Einziehung eines Gegenstandes ist angeordnet" h.objectOrder s,
  .any [f "Die Anordnung ist unzureichend" h.insufficient s, f "Die Anordnung ist nicht ausführbar" h.notEnforceable s],
  f "Eine Voraussetzung der §§ 73c oder 74c ist eingetreten oder bekanntgeworden" h.laterReason s,
  f "Dies geschah nach der Anordnung" h.afterOrder s]

def Act.open76a (h : Act) (s : String) : Guard := .all [
  f "Wegen der Straftat kann keine bestimmte Person verfolgt oder verurteilt werden" h.noPerson s,
  f "Die übrigen Voraussetzungen der Maßnahme liegen vor" h.otherPrereqs s,
  .neg (f "Antrag, Ermächtigung oder Strafverlangen fehlen" h.missingMotion s),
  .neg (f "Es ist bereits rechtskräftig entschieden" h.finalDecision s)]
def Act.p76a_1s1 (h : Act) (s : String) : Guard := .all [h.open76a s,
  f "Die Einziehung oder Unbrauchbarmachung ist vorgeschrieben" h.obligatory s]
def Act.p76a_1s2 (h : Act) (s : String) : Guard := .all [h.open76a s,
  f "Die Einziehung ist zugelassen" h.permitted s]
def Act.p76a_1s3 (h : Act) (s : String) : Guard := .all [
  f "Wegen der Straftat kann keine bestimmte Person verfolgt oder verurteilt werden" h.noPerson s,
  .any [f "Antrag, Ermächtigung oder Strafverlangen fehlen" h.missingMotion s,
        f "Es ist bereits rechtskräftig entschieden" h.finalDecision s]]
def Act.p76a_2s1 (h : Act) (s : String) : Guard := .all [
  f "Die Voraussetzungen der §§ 73, 73b und 73c liegen vor" h.proceedsPrereqs s,
  f "Die Verfolgung der Straftat ist verjährt" h.barred s]
def Act.p76a_2s2 (h : Act) (s : String) : Guard := .all [
  f "Die Voraussetzungen der §§ 74b und 74d liegen vor" h.securityPrereqs s,
  f "Die Verfolgung der Straftat ist verjährt" h.barred s]
def Act.p76a_3 (h : Act) (s : String) : Guard := .any [
  f "Das Gericht sieht von Strafe ab" h.dispensed s,
  f "Das Verfahren wird nach einer Ermessensvorschrift eingestellt" h.dropped s]
def Act.p76a_4s1 (h : Act) (s : String) : Guard := .all [
  f "Der Gegenstand ist wegen des Verdachts einer Katalogtat sichergestellt" h.seized s,
  f "Die Straftat gehört zu den in Satz 3 genannten" h.listed s,
  f "Der Gegenstand rührt aus einer rechtswidrigen Tat her" h.unlawfulOrigin s,
  f "Der Betroffene kann nicht wegen der zugrundeliegenden Straftat verfolgt oder verurteilt werden" h.affectedNotProsecutable s]
def Act.p76a_4s2 (h : Act) (s : String) : Guard := .all [
  f "Die Einziehung eines Gegenstandes wird nach Absatz 4 angeordnet" h.orderedUnder4 s,
  f "Die Entscheidung ist rechtskräftig" h.final s]
def Act.p76a_4s3 (h : Act) (s : String) : Guard :=
  f "Die Straftat gehört zu den in Satz 3 genannten" h.listed s

/-! ## § 76b -/

def Act.base76b (h : Act) (s : String) : Guard :=
  f "Es geht um die erweiterte oder selbständige Einziehung des Tatertrages oder seines Wertes nach §§ 73a, 76a" h.kind s
def Act.p76b_1s1 (h : Act) (s : String) : Guard := .all [h.base76b s,
  .neg (f "Es liegt ein Fall des § 78 Abs. 2 StGB vor" h.case78 s),
  .neg (f "Es liegt ein Fall des § 5 VStGB vor" h.caseVStGB s),
  .check "Dreißig Jahre sind seit dem Beginn abgelaufen, ohne Ruhenszeiten" (30 ≤ h.runningYears)]
def Act.p76b_1s2 (h : Act) (s : String) : Guard := .all [h.base76b s,
  f "Durch oder für die Tat hat der Täter, Teilnehmer oder andere etwas erlangt" h.obtained s,
  .check "Die Verjährung beginnt am Tag der Beendigung der Tat" (h.startDay == h.offenceEndDay)]
def Act.p76b_1s3 (h : Act) (s : String) : Guard := .all [h.base76b s,
  .any [f "Die Verjährung ruht nach § 78b" h.rests s, f "Die Verjährung wird nach § 78c unterbrochen" h.interrupted s]]
def Act.p76b_2 (h : Act) (s : String) : Guard := .all [h.base76b s,
  .any [f "Es liegt ein Fall des § 78 Abs. 2 StGB vor" h.case78 s, f "Es liegt ein Fall des § 5 VStGB vor" h.caseVStGB s]]

def Act.findings (h : Act) : List (Branch String) :=
  let b := fun (id src : String) (out : String) (g : Guard) => (⟨id, [src], h.actor, out, g, none⟩ : Branch String)
  [b "stgb-71-1" s71_1 "Die selbständige Anordnung der Unterbringung ist zulässig" (h.p71_1 s71_1),
   b "stgb-71-2" s71_2 "Die selbständige Entziehung der Fahrerlaubnis oder das selbständige Berufsverbot ist zulässig" (h.p71_2 s71_2),
   b "stgb-72-1s1" s72_1s1 "Nur die zur Zweckerreichung genügenden Maßregeln werden angeordnet" (h.p72_1s1 s72_1s1),
   b "stgb-72-1s2" s72_1s2 "Die den Täter am wenigsten beschwerende Maßregel hat Vorrang" (h.p72_1s2 s72_1s2),
   b "stgb-72-2" s72_2 "Die Maßregeln werden nebeneinander angeordnet" (h.p72_2 s72_2),
   b "stgb-72-3s1" s72_3s1 "Das Gericht bestimmt die Reihenfolge der Vollstreckung" (h.p72_3s1 s72_3s1),
   b "stgb-72-3s2" s72_3s2 "Das Gericht ordnet den Vollzug der nächsten Maßregel an" (h.p72_3s2 s72_3s2),
   b "stgb-72-3s3" s72_3s3 "§ 67c Abs. 2 Satz 4 und 5 sind anzuwenden" (h.p72_3s3 s72_3s3),
   b "stgb-73d-1s1" s73d_1s1 "Die Aufwendungen werden vom erlangten Wert abgezogen" (h.p73d_1s1 s73d_1s1),
   b "stgb-73d-1s2" s73d_1s2 "Tataufwendungen bleiben beim Abzug außer Betracht" (h.p73d_1s2 s73d_1s2),
   b "stgb-73d-2" s73d_2 "Umfang, Wert und aufgewendete Beträge dürfen geschätzt werden" (h.p73d_2 s73d_2),
   b "stgb-73e-1s1" s73e_1s1 "Die Einziehung ist soweit ausgeschlossen, wie der Anspruch erloschen ist" (h.p73e_1s1 s73e_1s1),
   b "stgb-73e-1s2" s73e_1s2 "Der Ausschluss gilt nicht für verjährte Ansprüche" (h.p73e_1s2 s73e_1s2),
   b "stgb-73e-2" s73e_2 "Die Einziehung beim Dritten ist ausgeschlossen" (h.p73e_2 s73e_2),
   b "stgb-75-1s1" s75_1s1 "Das Eigentum geht mit der Rechtskraft auf den Staat über" (h.p75_1s1 s75_1s1),
   b "stgb-75-1n1" s75_1n1 "Das Eigentum geht auf den Staat über, weil der Gegenstand dem Betroffenen gehört" (h.p75_1n1 s75_1n1),
   b "stgb-75-1n2" s75_1n2 "Das Eigentum geht auf den Staat über, weil der andere den Gegenstand in Kenntnis gewährt hat" (h.p75_1n2 s75_1n2),
   b "stgb-75-1s2" s75_1s2 "Das Eigentum geht nach sechs Monaten auf den Staat über" (h.p75_1s2 s75_1s2),
   b "stgb-75-2s1" s75_2s1 "Die Rechte Dritter bleiben bestehen" (h.p75_2s1 s75_2s1),
   b "stgb-75-2s2" s75_2s2 "Das Gericht ordnet das Erlöschen der Rechte Dritter an" (h.p75_2s2 s75_2s2),
   b "stgb-75-2s3" s75_2s3 "Das Gericht darf das Erlöschen des Rechts anordnen" (h.p75_2s3 s75_2s3),
   b "stgb-75-2n1" s75_2n1 "Das Erlöschen darf wegen leichtfertigen Beitrags angeordnet werden" (h.p75_2n1 s75_2n1),
   b "stgb-75-2n2" s75_2n2 "Das Erlöschen darf wegen verwerflichen Erwerbs angeordnet werden" (h.p75_2n2 s75_2n2),
   b "stgb-75-3" s75_3 "Die Anordnung wirkt als Veräußerungsverbot" (h.p75_3 s75_3),
   b "stgb-75-4" s75_4 "§ 91 InsO findet keine Anwendung" (h.p75_4 s75_4),
   b "stgb-76-1" s76_1 "Die nachträgliche Einziehung des Wertersatzes ist zulässig" (h.p76_1 s76_1),
   b "stgb-76a-1s1" s76a_1s1 "Das Gericht ordnet die Einziehung selbständig an" (h.p76a_1s1 s76a_1s1),
   b "stgb-76a-1s2" s76a_1s2 "Das Gericht darf die Einziehung selbständig anordnen" (h.p76a_1s2 s76a_1s2),
   b "stgb-76a-1s3" s76a_1s3 "Die selbständige Einziehung wird nicht angeordnet" (h.p76a_1s3 s76a_1s3),
   b "stgb-76a-2s1" s76a_2s1 "Die selbständige Einziehung ist trotz Verjährung der Verfolgung zulässig" (h.p76a_2s1 s76a_2s1),
   b "stgb-76a-2s2" s76a_2s2 "Die selbständige Anordnung ist trotz Verjährung der Verfolgung zulässig" (h.p76a_2s2 s76a_2s2),
   b "stgb-76a-3" s76a_3 "Absatz 1 ist anzuwenden" (h.p76a_3 s76a_3),
   b "stgb-76a-4s1" s76a_4s1 "Der Gegenstand soll selbständig eingezogen werden" (h.p76a_4s1 s76a_4s1),
   b "stgb-76a-4s2" s76a_4s2 "Das Eigentum geht mit der Rechtskraft auf den Staat über" (h.p76a_4s2 s76a_4s2),
   b "stgb-76a-4s3" s76a_4s3 "Die Straftat gehört zum Katalog des Satzes 3" (h.p76a_4s3 s76a_4s3),
   b "stgb-76b-1s1" s76b_1s1 "Die Einziehung ist verjährt" (h.p76b_1s1 s76b_1s1),
   b "stgb-76b-1s2" s76b_1s2 "Die Verjährung beginnt mit der Beendigung der Tat" (h.p76b_1s2 s76b_1s2),
   b "stgb-76b-1s3" s76b_1s3 "Ruhen und Unterbrechung der Verjährung sind zu beachten" (h.p76b_1s3 s76b_1s3),
   b "stgb-76b-2" s76b_2 "Die Einziehung verjährt nicht" (h.p76b_2 s76b_2)]

namespace Examples

/-- Alle Tatsachen festgestellt, alle Beträge, Fristen und Zeiträume eingehalten. -/
def full : Act := {
  actor := "Anna Meier",
  psych := .yes, addiction := .yes, licence := .yes, ban := .yes, incapable := .yes, unfitForTrial := .yes, infeasible := .yes,
  measuresMet := 2, purposeByFewer := .yes, suitableMeasures := 2, otherByLaw := .no, custodialMeasures := 2,
  endOfEnforcement := .yes, purposeRequires := .yes,
  determination := .yes, acquired := 1000, expenses := 300, deducted := 200, netValue := 800, offenceExpenses := 100,
  victimObligation := .no, estimated := .yes,
  proceeds73 := .yes, claimExpired := .yes, byLimitation := .no, excluded := 500, expiredAmount := 500,
  case73b := .yes, valueGone := .yes, knew := .no, reckless := .no,
  ordered := .yes, final := .yes, belongs := .yes, provided := .yes, noticeMonths := 6, registered := .no,
  thirdRight := .yes, extinguished := .no, case74b := .no, case74 := .yes, contributed := .yes, wrongful := .yes,
  transferred := .no, case111d := .yes,
  objectOrder := .yes, insufficient := .yes, notEnforceable := .yes, laterReason := .yes, afterOrder := .yes,
  noPerson := .yes, otherPrereqs := .yes, obligatory := .yes, permitted := .yes, missingMotion := .no, finalDecision := .no,
  proceedsPrereqs := .yes, securityPrereqs := .yes, barred := .yes, dispensed := .yes, dropped := .yes,
  seized := .yes, listed := .yes, unlawfulOrigin := .yes, affectedNotProsecutable := .yes, orderedUnder4 := .yes,
  kind := .yes, runningYears := 30, startDay := 100, offenceEndDay := 100, obtained := .yes, rests := .yes,
  interrupted := .yes, case78 := .no, caseVStGB := .no }

theorem unterbringung_and_massregeln_need_the_inability_to_try_and_the_purpose :
    (full.p71_1 s71_1).established ∧
    (({ full with psych := .no, addiction := .no } : Act).p71_1 s71_1).established == false ∧
    (({ full with incapable := .no } : Act).p71_1 s71_1).established ∧
    (({ full with incapable := .no, unfitForTrial := .unknown } : Act).p71_1 s71_1).established == false ∧
    (({ full with infeasible := .no } : Act).p71_1 s71_1).established == false ∧
    (({ full with licence := .no } : Act).p71_2 s71_2).established ∧
    (({ full with licence := .no, ban := .no } : Act).p71_2 s71_2).established == false ∧
    (({ full with infeasible := .unknown } : Act).p71_2 s71_2).established == false ∧
    (full.p72_1s1 s72_1s1).established ∧
    (({ full with measuresMet := 1 } : Act).p72_1s1 s72_1s1).established == false ∧
    (({ full with purposeByFewer := .unknown } : Act).p72_1s1 s72_1s1).established == false ∧
    (full.p72_1s2 s72_1s2).established ∧
    (({ full with suitableMeasures := 1 } : Act).p72_1s2 s72_1s2).established == false ∧
    (({ full with purposeByFewer := .no } : Act).p72_2 s72_2).established ∧
    (full.p72_2 s72_2).established == false ∧
    (({ full with purposeByFewer := .no, otherByLaw := .yes } : Act).p72_2 s72_2).established == false ∧
    (({ full with purposeByFewer := .no, otherByLaw := .unknown } : Act).p72_2 s72_2).established == false ∧
    (({ full with purposeByFewer := .no, measuresMet := 1 } : Act).p72_2 s72_2).established == false ∧
    (full.p72_3s1 s72_3s1).established ∧
    (({ full with custodialMeasures := 1 } : Act).p72_3s1 s72_3s1).established == false ∧
    (full.p72_3s2 s72_3s2).established ∧
    (({ full with endOfEnforcement := .no } : Act).p72_3s2 s72_3s2).established == false ∧
    (({ full with purposeRequires := .no } : Act).p72_3s2 s72_3s2).established == false ∧
    (full.p72_3s3 s72_3s3).established ∧
    (({ full with custodialMeasures := 1 } : Act).p72_3s3 s72_3s3).established == false := by
  decide +kernel

theorem wert_and_ausschluss_need_the_amounts_and_the_expired_claims :
    (full.p73d_1s1 s73d_1s1).established ∧
    (({ full with netValue := 700 } : Act).p73d_1s1 s73d_1s1).established == false ∧
    (({ full with deducted := 250, netValue := 750 } : Act).p73d_1s1 s73d_1s1).established ∧
    (({ full with deducted := 350, netValue := 650 } : Act).p73d_1s1 s73d_1s1).established == false ∧
    (({ full with determination := .unknown } : Act).p73d_1s1 s73d_1s1).established == false ∧
    (full.p73d_1s2 s73d_1s2).established ∧
    (({ full with deducted := 250, netValue := 750 } : Act).p73d_1s2 s73d_1s2).established == false ∧
    (({ full with victimObligation := .yes } : Act).p73d_1s2 s73d_1s2).established == false ∧
    (({ full with offenceExpenses := 0 } : Act).p73d_1s2 s73d_1s2).established == false ∧
    (full.p73d_2 s73d_2).established ∧
    (({ full with estimated := .no } : Act).p73d_2 s73d_2).established == false ∧
    (({ full with determination := .unknown } : Act).p73d_2 s73d_2).established == false ∧
    (full.p73e_1s1 s73e_1s1).established ∧
    (({ full with byLimitation := .yes } : Act).p73e_1s1 s73e_1s1).established == false ∧
    (({ full with excluded := 600 } : Act).p73e_1s1 s73e_1s1).established == false ∧
    (({ full with claimExpired := .no } : Act).p73e_1s1 s73e_1s1).established == false ∧
    (({ full with byLimitation := .yes } : Act).p73e_1s2 s73e_1s2).established ∧
    (full.p73e_1s2 s73e_1s2).established == false ∧
    (({ full with byLimitation := .unknown } : Act).p73e_1s2 s73e_1s2).established == false ∧
    (full.p73e_2 s73e_2).established ∧
    (({ full with knew := .yes } : Act).p73e_2 s73e_2).established == false ∧
    (({ full with reckless := .yes } : Act).p73e_2 s73e_2).established == false ∧
    (({ full with knew := .unknown } : Act).p73e_2 s73e_2).established == false ∧
    (({ full with valueGone := .no } : Act).p73e_2 s73e_2).established == false ∧
    (({ full with case73b := .no } : Act).p73e_2 s73e_2).established == false := by
  decide +kernel

theorem eigentumsuebergang_and_rechte_dritter_need_the_listed_cases :
    (full.p75_1n1 s75_1n1).established ∧
    (({ full with belongs := .no } : Act).p75_1n1 s75_1n1).established == false ∧
    (({ full with final := .no } : Act).p75_1n1 s75_1n1).established == false ∧
    (({ full with belongs := .no } : Act).p75_1n2 s75_1n2).established ∧
    (({ full with provided := .no } : Act).p75_1n2 s75_1n2).established == false ∧
    (({ full with belongs := .no, provided := .no } : Act).p75_1s1 s75_1s1).established == false ∧
    (full.p75_1s1 s75_1s1).established ∧
    (({ full with belongs := .no, provided := .no } : Act).p75_1s2 s75_1s2).established ∧
    (({ full with belongs := .no, provided := .no, noticeMonths := 5 } : Act).p75_1s2 s75_1s2).established == false ∧
    (({ full with belongs := .no, provided := .no, registered := .yes } : Act).p75_1s2 s75_1s2).established == false ∧
    (({ full with belongs := .no, provided := .no, registered := .unknown } : Act).p75_1s2 s75_1s2).established == false ∧
    (full.p75_1s2 s75_1s2).established == false ∧
    (full.p75_2s1 s75_2s1).established ∧
    (({ full with case74b := .yes } : Act).p75_2s1 s75_2s1).established == false ∧
    (({ full with extinguished := .yes } : Act).p75_2s1 s75_2s1).established == false ∧
    (({ full with thirdRight := .no } : Act).p75_2s1 s75_2s1).established == false ∧
    (({ full with case74b := .yes } : Act).p75_2s2 s75_2s2).established ∧
    (full.p75_2s2 s75_2s2).established == false ∧
    (full.p75_2s3 s75_2s3).established ∧
    (({ full with case74 := .no } : Act).p75_2s3 s75_2s3).established == false ∧
    (({ full with contributed := .no } : Act).p75_2n1 s75_2n1).established == false ∧
    (({ full with contributed := .no } : Act).p75_2n2 s75_2n2).established ∧
    (({ full with contributed := .no, wrongful := .unknown } : Act).p75_2s3 s75_2s3).established == false ∧
    (full.p75_3 s75_3).established ∧
    (({ full with transferred := .yes } : Act).p75_3 s75_3).established == false ∧
    (({ full with ordered := .no } : Act).p75_3 s75_3).established == false ∧
    (full.p75_4 s75_4).established ∧
    (({ full with case111d := .no } : Act).p75_4 s75_4).established == false := by
  decide +kernel

theorem wertersatz_and_selbstaendige_einziehung_need_their_premises :
    (full.p76_1 s76_1).established ∧
    (({ full with afterOrder := .no } : Act).p76_1 s76_1).established == false ∧
    (({ full with insufficient := .no, notEnforceable := .no } : Act).p76_1 s76_1).established == false ∧
    (({ full with insufficient := .no } : Act).p76_1 s76_1).established ∧
    (({ full with laterReason := .unknown } : Act).p76_1 s76_1).established == false ∧
    (full.p76a_1s1 s76a_1s1).established ∧
    (({ full with noPerson := .no } : Act).p76a_1s1 s76a_1s1).established == false ∧
    (({ full with missingMotion := .yes } : Act).p76a_1s1 s76a_1s1).established == false ∧
    (({ full with finalDecision := .yes } : Act).p76a_1s1 s76a_1s1).established == false ∧
    (({ full with obligatory := .no } : Act).p76a_1s1 s76a_1s1).established == false ∧
    (({ full with obligatory := .no } : Act).p76a_1s2 s76a_1s2).established ∧
    (({ full with permitted := .no } : Act).p76a_1s2 s76a_1s2).established == false ∧
    (({ full with missingMotion := .yes } : Act).p76a_1s3 s76a_1s3).established ∧
    (({ full with finalDecision := .yes } : Act).p76a_1s3 s76a_1s3).established ∧
    (full.p76a_1s3 s76a_1s3).established == false ∧
    (({ full with noPerson := .no, missingMotion := .yes } : Act).p76a_1s3 s76a_1s3).established == false ∧
    (full.p76a_2s1 s76a_2s1).established ∧
    (({ full with barred := .no } : Act).p76a_2s1 s76a_2s1).established == false ∧
    (({ full with proceedsPrereqs := .no } : Act).p76a_2s1 s76a_2s1).established == false ∧
    (full.p76a_2s2 s76a_2s2).established ∧
    (({ full with securityPrereqs := .unknown } : Act).p76a_2s2 s76a_2s2).established == false ∧
    (full.p76a_3 s76a_3).established ∧
    (({ full with dispensed := .no } : Act).p76a_3 s76a_3).established ∧
    (({ full with dispensed := .no, dropped := .no } : Act).p76a_3 s76a_3).established == false ∧
    (full.p76a_4s1 s76a_4s1).established ∧
    (({ full with listed := .no } : Act).p76a_4s1 s76a_4s1).established == false ∧
    (({ full with seized := .no } : Act).p76a_4s1 s76a_4s1).established == false ∧
    (({ full with unlawfulOrigin := .unknown } : Act).p76a_4s1 s76a_4s1).established == false ∧
    (full.p76a_4s2 s76a_4s2).established ∧
    (({ full with final := .no } : Act).p76a_4s2 s76a_4s2).established == false ∧
    (full.p76a_4s3 s76a_4s3).established ∧
    (({ full with listed := .no } : Act).p76a_4s3 s76a_4s3).established == false := by
  decide +kernel

theorem verjaehrung_der_einziehung_needs_thirty_years_and_the_start :
    (full.p76b_1s1 s76b_1s1).established ∧
    (({ full with runningYears := 29 } : Act).p76b_1s1 s76b_1s1).established == false ∧
    (({ full with case78 := .yes } : Act).p76b_1s1 s76b_1s1).established == false ∧
    (({ full with caseVStGB := .yes } : Act).p76b_1s1 s76b_1s1).established == false ∧
    (({ full with kind := .no } : Act).p76b_1s1 s76b_1s1).established == false ∧
    (({ full with caseVStGB := .unknown } : Act).p76b_1s1 s76b_1s1).established == false ∧
    (full.p76b_1s2 s76b_1s2).established ∧
    (({ full with startDay := 90 } : Act).p76b_1s2 s76b_1s2).established == false ∧
    (({ full with obtained := .no } : Act).p76b_1s2 s76b_1s2).established == false ∧
    (full.p76b_1s3 s76b_1s3).established ∧
    (({ full with rests := .no } : Act).p76b_1s3 s76b_1s3).established ∧
    (({ full with rests := .no, interrupted := .no } : Act).p76b_1s3 s76b_1s3).established == false ∧
    (({ full with case78 := .yes } : Act).p76b_2 s76b_2).established ∧
    (({ full with caseVStGB := .yes } : Act).p76b_2 s76b_2).established ∧
    (full.p76b_2 s76b_2).established == false ∧
    (({ full with case78 := .yes, kind := .no } : Act).p76b_2 s76b_2).established == false := by
  decide +kernel

private def demo (id description : String) (h : Act) : PackageCase :=
  ⟨"stgb-" ++ id, description, h.findings, none, [],
    ["Die tatsächlichen Voraussetzungen, Ermessenserwägungen, Verfahrensstände und Zeitpunkte sind festgestellt; Beträge, Fristen und Zeiträume werden nachgerechnet."]⟩
def cases : List PackageCase := [
  demo "71-hospital" "Die Hauptverhandlung ist wegen Schuldunfähigkeit und Verhandlungsunfähigkeit undurchführbar." full,
  demo "71-licence-only" "Verhandlungsunfähigkeit; selbständige Entziehung der Fahrerlaubnis oder Berufsverbot." ({ full with psych := .no, addiction := .no, incapable := .no } : Act),
  demo "71-trial-possible" "Das Strafverfahren ist durchführbar." ({ full with infeasible := .no } : Act),
  demo "71-no-measure" "Weder Unterbringung noch Entziehung noch Berufsverbot kommen in Betracht." ({ full with psych := .no, addiction := .no, licence := .no, ban := .no } : Act),
  demo "72-fewer-suffice" "Der Zweck ist durch einzelne von zwei Maßregeln zu erreichen." full,
  demo "72-side-by-side" "Der Zweck erfordert beide Maßregeln; sie werden nebeneinander angeordnet." ({ full with purposeByFewer := .no } : Act),
  demo "72-one-measure" "Nur die Voraussetzungen einer Maßregel sind erfüllt." ({ full with measuresMet := 1 } : Act),
  demo "72-law-otherwise" "Das Gesetz bestimmt etwas anderes." ({ full with purposeByFewer := .no, otherByLaw := .yes } : Act),
  demo "72-one-custodial" "Nur eine freiheitsentziehende Maßregel ist angeordnet." ({ full with custodialMeasures := 1 } : Act),
  demo "72-not-ending" "Der Vollzug der vorangehenden Maßregel endet noch nicht." ({ full with endOfEnforcement := .no } : Act),
  demo "72-purpose-gone" "Der Zweck erfordert die Unterbringung nicht mehr." ({ full with purposeRequires := .no } : Act),
  demo "73d-net-value" "Erlangt 1000, Aufwendungen 300, davon 100 Tataufwendungen; 200 werden abgezogen." full,
  demo "73d-miscalculated" "Der Wert nach Abzug stimmt nicht mit dem erlangten Wert überein." ({ full with netValue := 700 } : Act),
  demo "73d-offence-expenses-deducted" "Auch die Tataufwendungen von 100 sind abgezogen." ({ full with deducted := 250, netValue := 750 } : Act),
  demo "73d-owed-to-victim" "Die Aufwendungen sind Leistungen an den Verletzten." ({ full with victimObligation := .yes } : Act),
  demo "73d-exact" "Der Wert ist genau bestimmt, nicht geschätzt." ({ full with estimated := .no } : Act),
  demo "73e-claim-expired" "Der Anspruch des Verletzten ist durch Erfüllung erloschen." full,
  demo "73e-limitation" "Der Anspruch ist durch Verjährung erloschen." ({ full with byLimitation := .yes } : Act),
  demo "73e-too-much" "Die Einziehung von 600 übersteigt den erloschenen Anspruch von 500." ({ full with excluded := 600 } : Act),
  demo "73e-knew" "Dem Betroffenen waren die Umstände beim Wegfall der Bereicherung bekannt." ({ full with knew := .yes } : Act),
  demo "73e-reckless" "Dem Betroffenen waren die Umstände leichtfertig unbekannt." ({ full with reckless := .yes } : Act),
  demo "73e-value-present" "Der Wert ist noch im Vermögen vorhanden." ({ full with valueGone := .no } : Act),
  demo "75-owner" "Der Gegenstand gehört dem Betroffenen; das Eigentum geht mit der Rechtskraft über." full,
  demo "75-provided" "Der Gegenstand gehört einem anderen, der ihn in Kenntnis gewährt hat." ({ full with belongs := .no } : Act),
  demo "75-six-months" "Der Gegenstand gehört einem Unbeteiligten; sechs Monate sind abgelaufen." ({ full with belongs := .no, provided := .no } : Act),
  demo "75-five-months" "Erst fünf Monate seit der Mitteilung." ({ full with belongs := .no, provided := .no, noticeMonths := 5 } : Act),
  demo "75-registered" "Der Berechtigte hat sein Recht angemeldet." ({ full with belongs := .no, provided := .no, registered := .yes } : Act),
  demo "75-not-final" "Die Entscheidung ist noch nicht rechtskräftig." ({ full with final := .no } : Act),
  demo "75-third-party-right" "Das Recht des Dritten bleibt bestehen." full,
  demo "75-74b" "Fall des § 74b: das Gericht ordnet das Erlöschen an." ({ full with case74b := .yes, case74 := .no } : Act),
  demo "75-extinguished" "Das Erlöschen des Rechts ist angeordnet." ({ full with extinguished := .yes } : Act),
  demo "75-no-third-right" "Es besteht kein Recht Dritter." ({ full with thirdRight := .no } : Act),
  demo "75-only-reckless" "Der Dritte hat nur leichtfertig beigetragen." ({ full with wrongful := .no } : Act),
  demo "75-no-74" "Weder § 74 noch § 74a liegt vor." ({ full with case74 := .no } : Act),
  demo "75-transferred" "Das Eigentum ist bereits auf den Staat übergegangen." ({ full with transferred := .yes } : Act),
  demo "75-no-111d" "Kein Fall des § 111d StPO." ({ full with case111d := .no } : Act),
  demo "76-later-value" "Nach der Anordnung ist die Einziehung nicht mehr ausführbar." full,
  demo "76-before-order" "Der Umstand ist schon vor der Anordnung eingetreten." ({ full with afterOrder := .no } : Act),
  demo "76-executable" "Die Einziehung ist ausreichend und ausführbar." ({ full with insufficient := .no, notEnforceable := .no } : Act),
  demo "76a-no-person" "Keine bestimmte Person kann verfolgt werden." full,
  demo "76a-person-known" "Eine bestimmte Person kann verfolgt werden." ({ full with noPerson := .no } : Act),
  demo "76a-no-motion" "Der erforderliche Antrag fehlt." ({ full with missingMotion := .yes } : Act),
  demo "76a-decided" "Über die Einziehung ist bereits rechtskräftig entschieden." ({ full with finalDecision := .yes } : Act),
  demo "76a-permitted-only" "Die Einziehung ist nur zugelassen, nicht vorgeschrieben." ({ full with obligatory := .no } : Act),
  demo "76a-not-permitted" "Die Einziehung ist weder vorgeschrieben noch zugelassen." ({ full with obligatory := .no, permitted := .no } : Act),
  demo "76a-not-time-barred" "Die Verfolgung ist nicht verjährt." ({ full with barred := .no } : Act),
  demo "76a-no-dispense" "Weder Absehen von Strafe noch Einstellung." ({ full with dispensed := .no, dropped := .no } : Act),
  demo "76a-not-listed" "Keine Katalogtat." ({ full with listed := .no } : Act),
  demo "76a-not-final" "Die Entscheidung nach Absatz 4 ist nicht rechtskräftig." ({ full with final := .no } : Act),
  demo "76b-thirty-years" "Dreißig Jahre ohne Ruhenszeiten seit der Beendigung der Tat." full,
  demo "76b-twenty-nine" "Erst 29 Jahre sind abgelaufen." ({ full with runningYears := 29 } : Act),
  demo "76b-never-barred" "Die Tat fällt unter § 78 Abs. 2 StGB." ({ full with case78 := .yes } : Act),
  demo "76b-international-crime" "Verbrechen nach § 5 VStGB." ({ full with caseVStGB := .yes } : Act),
  demo "76b-start-differs" "Die Verjährung beginnt nicht am Tag der Beendigung." ({ full with startDay := 90 } : Act),
  demo "76b-no-rest" "Weder Ruhen noch Unterbrechung." ({ full with rests := .no, interrupted := .no } : Act),
  demo "76b-other-kind" "Es geht nicht um erweiterte oder selbständige Einziehung des Tatertrages." ({ full with kind := .no } : Act)
]

end Examples

def package : Package := ⟨"consequences-four",
  "Maßregeln, Wert des Erlangten, Wirkung der Einziehung, Wertersatz und Verjährung nach §§ 71 bis 76b StGB",
  Examples.cases⟩

end GermanLegalLean.StGB.ConsequencesFour
