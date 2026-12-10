import GermanLegalLean.Statutes.BGB.EuropeanTravelInsolvency
import GermanLegalLean.Statutes.BGB.PackageTravelInsolvency

namespace GermanLegalLean.BGB.TravelPrepaymentAndReturn

open PackageTravelContracts (Trip fact gap)
open PackageTravelChangeEvidence (Booking Declaration)
open EuropeanTravelInsolvency (ForeignSecurity AuthorityRequirement)
open PackageTravelInsolvency (ProtectionAgreement Turnover)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev measureSource := "bgb.651t.1.return-agreements-and-precompletion-price-payments-conditional"
abbrev coverSource := "bgb.651t.1.1.effective-domestic-or-qualifying-foreign-insolvency-protection"
abbrev informationSource := "bgb.651t.1.2.clear-intelligible-prominent-insolvency-contact-information"

inductive ActKind where
  | arrangingReturn (concernsReturnTransportOfThisTraveller : Evidence)
  | requestingPayment (chargeTowardsTheAgreedTravelPrice : Evidence)
  | acceptingPayment (paymentTowardsTheAgreedTravelPrice : Evidence)
  deriving Repr

inductive Completion where
  | ended (event : Occurrence)
  | continuingThrough (observedThrough : Tick) (actualContinuationEstablished : Evidence)
  | unknown | disputed
  deriving Repr

structure Act where
  contract : String
  organiser : String
  traveller : String
  occurrence : Occurrence
  kind : ActKind
  occursBeforeCompletionAtSharedTick : Evidence := .unknown
  linkedBeforeConclusion : Evidence := .unknown
  deriving Repr

def Act.beforeCompletion (a : Act) (completion : Completion) (t : Trip) : Guard :=
  match completion with
  | .ended ending => .all [
    .check "Tatsächliche Reisebeendigung ist eigenständig bezeichnet" !ending.name.isEmpty,
    ending.observed t.asOf "Tatsächliche Beendigung der konkreten Pauschalreise" [measureSource],
    LinkedOnlineTravel.evidenceTimeline [ending,a.occurrence] measureSource,
    if a.occurrence.name == ending.name then
      if a.occursBeforeCompletionAtSharedTick == .yes then
        fact measureSource "Derselbe Vorgang wird zugleich als vor sich selbst eingetreten bezeichnet" .disputed
      else .check "Derselbe Vorgang kann der Reisebeendigung nicht vorausgehen" false
    else if a.occurrence.atTime == ending.atTime then
      fact measureSource "Preisforderung oder Annahme lag bei gleicher Zeitmarke vor der Beendigung"
        a.occursBeforeCompletionAtSharedTick
    else .check "Preisforderung oder Annahme erfolgte vor der tatsächlichen Beendigung der Pauschalreise"
      (a.occurrence.atTime < ending.atTime)]
  | .continuingThrough last known => .all [
    .check "Zeitraum der beobachteten Fortdauer ist durch den Bewertungszeitpunkt gedeckt" (last ≤ t.asOf),
    if a.occurrence.atTime ≤ last then
      fact measureSource "Die Pauschalreise lief am Zeitpunkt des konkreten Vorgangs tatsächlich noch" known
    else gap measureSource "Reise war beim geprüften späteren Zahlungsereignis noch nicht beendet"]
  | .unknown => gap measureSource "Beendigung oder belegte Fortdauer der Pauschalreise beim Zahlungsereignis"
  | .disputed => fact measureSource "Zeitpunkt der Reisebeendigung ist streitig" .disputed

def Act.inScope (a : Act) (c : PackageTravelInsolvency.Context) (completion : Completion)
    (currentVersionApplies : Evidence) : Guard := .all [
  fact measureSource "Der gepinnte Stand von § 651t ist bei der konkreten Handlung nach rechtlicher Prüfung anwendbar"
    currentVersionApplies,
  .check "Bewerteter Vorgang ist derselben Buchung, demselben Reisenden und Veranstalter zugeordnet"
    (a.contract == c.booking.contractId && a.organiser == c.booking.organiser &&
      a.traveller == c.trip.traveller && !a.occurrence.name.isEmpty),
  a.occurrence.observed c.trip.asOf "Konkret geprüfte Vereinbarung, Zahlungsforderung oder Annahme" [measureSource],
  c.booking.withConclusion c.trip measureSource fun closing => .all [
    LinkedOnlineTravel.evidenceTimeline [closing,a.occurrence] measureSource,
    if closing.atTime ≤ a.occurrence.atTime then .top
    else fact measureSource "Der Vorgang vor förmlichem Vertragsschluss ist nach rechtlicher Prüfung genau diesem später festgestellten Reisevertrag zugeordnet"
      a.linkedBeforeConclusion],
  match a.kind with
  | .arrangingReturn assigned => fact measureSource "Der Veranstalter vereinbart die Rückbeförderung genau dieses Reisenden" assigned
  | .requestingPayment assigned => .all [
    fact measureSource "Die konkrete Forderung richtet sich auf Zahlung des Reisepreises" assigned,
    a.beforeCompletion completion c.trip]
  | .acceptingPayment assigned => .all [
    fact measureSource "Der Veranstalter nimmt die konkrete Zahlung des Reisenden auf den Reisepreis an" assigned,
    a.beforeCompletion completion c.trip]]

structure Contact where
  id : String
  name : String
  channels : List String
  detailsReachTheCorrectInstitution : Evidence := .unknown
  deriving Repr

def Contact.presentFor (d : Contact) (expected : String) : Guard := .all [
  if !expected.isEmpty && d.id == expected then .top
  else gap informationSource "Kontaktangaben gehören zu genau der vorgeschriebenen Einrichtung",
  .check "Name und konkrete Kontaktangaben sind bereitgestellt"
    (!d.name.isEmpty && !d.channels.isEmpty && d.channels.all (!·.isEmpty)),
  fact informationSource "Die bereitgestellten Kontaktdaten führen zu der rechtlich bezeichneten Einrichtung"
    d.detailsReachTheCorrectInstitution]

structure Disclosure where
  protectionDocument : String
  declaration : Declaration
  madeAvailableForTheResponsibleOrganiser : Evidence := .unknown
  institution : Contact
  publicAuthority : Datum (Option Contact) := .unknown
  clear : Evidence := .unknown
  intelligible : Evidence := .unknown
  prominent : Evidence := .unknown
  availableByActionAtSharedTick : Evidence := .unknown
  deriving Repr

def Disclosure.authorityInformation (d : Disclosure) : AuthorityRequirement → Guard
  | .designated id =>
    d.publicAuthority.checked "Name und Kontaktdaten der im Fall benannten zuständigen Behörde" [informationSource] fun
      | some details => details.presentFor id
      | none => fact informationSource "Erforderliche Angaben zur benannten Behörde wurden nachweislich nicht bereitgestellt" .no
  | .noApplicableAuthority assessed =>
    fact informationSource "Der andere Staat hat für den konkreten Insolvenzschutz keine hier zu benennende Behörde bestimmt" assessed
  | .unknown => gap informationSource "Im fremden Sicherungsregime gegebenenfalls zu benennende zuständige Behörde"
  | .disputed => fact informationSource "Benennung der zuständigen ausländischen Behörde ist streitig" .disputed

def Disclosure.availableBeforeEvent (d : Disclosure) (c : PackageTravelInsolvency.Context) (act : Occurrence)
    (document institution : String) : Guard := .all [
  .check "Der für die Angaben maßgebliche Vorgang ist bezeichnet" !act.name.isEmpty,
  act.observed c.trip.asOf "Tatsächlich festgestellter Vorgang, für den die Angaben bereitstehen mussten" [informationSource],
  if d.protectionDocument == document && !document.isEmpty then .top
  else gap informationSource "Mitteilung ist der für den konkreten Vorgang herangezogenen Absicherung zugeordnet",
  if d.declaration.sender == c.booking.organiser then .top
  else fact informationSource "Mitteilung einer anderen Person ist dem verantwortlichen Veranstalter zurechenbar"
    d.madeAvailableForTheResponsibleOrganiser,
  d.declaration.withReceipt c.booking c.trip d.declaration.sender c.trip.traveller informationSource fun received =>
    if d.declaration.issued.name == act.name && received == act.atTime then
      if d.availableByActionAtSharedTick == .yes then
        fact informationSource "Ereignis mit derselben Kennung und Zeitmarke wird zugleich als früher bereitgestellt bezeichnet" .disputed
      else .check "Die Information ist als eigenständige frühere Bereitstellung belegt" false
    else if received == act.atTime then
      fact informationSource "Angaben waren bei gleicher Zeitmarke vor der Vereinbarung oder Zahlungshandlung bereitgestellt"
        d.availableByActionAtSharedTick
    else .check "Mitteilung ist vor dem konkret geprüften Vorgang bereitgestellt worden" (received < act.atTime),
  LinkedOnlineTravel.evidenceTimeline [d.declaration.issued,act] informationSource,
  d.institution.presentFor institution,
  fact informationSource "Insolvenzschutzangaben sind klar bereitgestellt" d.clear,
  fact informationSource "Insolvenzschutzangaben sind verständlich bereitgestellt" d.intelligible,
  fact informationSource "Insolvenzschutzangaben sind hervorgehoben bereitgestellt" d.prominent]

structure DomesticOption where
  policy : ProtectionAgreement
  turnover : Turnover
  information : Datum (Option Disclosure) := .unknown
  coverAlreadyEffectiveAtSharedBeginning : Evidence := .unknown
  deriving Repr

structure ForeignOption where
  policy : ForeignSecurity
  information : Datum (Option Disclosure) := .unknown
  deriving Repr

structure Case where
  context : PackageTravelInsolvency.Context
  completion : Completion
  domestic : Datum (Option DomesticOption) := .unknown
  foreign : Datum (Option ForeignOption) := .unknown
  currentVersionApplies : Evidence := .unknown
  deriving Repr

private def suppliedInformation (stored : Datum (Option Disclosure)) (test : Disclosure → Guard) : Guard :=
  stored.checked "Zugeordnete Mitteilung des Namens und der Kontaktdaten für diese Sicherung" [informationSource] fun
    | some disclosure => test disclosure
    | none => fact informationSource "Unterrichtung zu genau dieser Sicherung fehlt nach vollständiger Sachprüfung" .no

private def coverageTimeline (a : Act) (starts : Occurrence) (ended : Datum (Option Occurrence)) (t : Trip) : Guard :=
  let ending := ended.value?.join.toList
  let relevant := (a.occurrence :: starts :: ending).filter (·.atTime ≤ t.asOf)
  LinkedOnlineTravel.evidenceTimeline relevant coverSource

def DomesticOption.covering (o : DomesticOption) (c : Case) (a : Act) : Guard := .all [
  o.policy.satisfiesDomesticAt c.context a.occurrence.atTime o.turnover,
  coverageTimeline a o.policy.operativeFrom o.policy.ended c.context.trip,
  if o.policy.operativeFrom.atTime == a.occurrence.atTime then
    fact coverSource "Der innerstaatliche Schutz war bei gleicher Zeitmarke bereits beim konkret geprüften Vorgang wirksam"
      o.coverAlreadyEffectiveAtSharedBeginning
  else .top]

def DomesticOption.informedAt (o : DomesticOption) (c : PackageTravelInsolvency.Context) (a : Occurrence) : Guard :=
  .all [
    if o.policy.contract == c.booking.contractId && o.policy.organiser == c.booking.organiser then .top
    else gap informationSource "Der bezeichnete Absicherer ist diesem Reisevertrag und Veranstalter zugeordnet",
    suppliedInformation o.information fun d => d.availableBeforeEvent c a o.policy.id o.policy.provider]

def DomesticOption.informed (o : DomesticOption) (c : Case) (a : Act) : Guard :=
  o.informedAt c.context a.occurrence

def ForeignOption.covering (f : ForeignOption) (c : Case) (a : Act) : Guard := .all [
  f.policy.inForceAt c.context.booking c.context.trip a.occurrence.atTime,
  coverageTimeline a f.policy.provedInForceFrom f.policy.ended c.context.trip]

def ForeignOption.informedAt (f : ForeignOption) (c : PackageTravelInsolvency.Context) (a : Occurrence) : Guard := .all [
  f.policy.establishment.inOtherEeaState c.booking c.trip,
  if f.policy.establishment.state == f.policy.managingState then .top
  else gap informationSource "Bezeichnete Einrichtung und Behörde sind der Sicherung im Niederlassungsstaat zugeordnet",
  suppliedInformation f.information fun d => .all [
    d.availableBeforeEvent c a f.policy.document f.policy.provider,
    d.authorityInformation f.policy.authority]]

def ForeignOption.informed (f : ForeignOption) (c : Case) (a : Act) : Guard :=
  f.informedAt c.context a.occurrence

def Case.domesticPath (c : Case) (source : String) (test : DomesticOption → Guard) : Guard :=
  c.domestic.checked "Geprüfte innerstaatliche Absicherung des Reisevertrags" [source] fun
    | some option => test option
    | none => fact source "Innerstaatliche Absicherung fehlt nach vollständiger Sachprüfung" .no

def Case.foreignPath (c : Case) (source : String) (test : ForeignOption → Guard) : Guard :=
  c.foreign.checked "Geprüfte Sicherheit nach § 651s für diesen Reisevertrag" [source] fun
    | some option => test option
    | none => fact source "Absicherung nach § 651s fehlt nach vollständiger Sachprüfung" .no

def Case.protectedAt (c : Case) (a : Act) : Guard := .all [
  a.inScope c.context c.completion c.currentVersionApplies,.any [
    c.domesticPath coverSource (·.covering c a),c.foreignPath coverSource (·.covering c a)]]

def Case.informationForAct (c : Case) (a : Act) : Guard := .all [
  a.inScope c.context c.completion c.currentVersionApplies,.any [
    c.domesticPath informationSource (·.informed c a),c.foreignPath informationSource (·.informed c a)]]

def Case.sameRouteConditions (c : Case) (a : Act) : Guard := .any [
  c.domesticPath coverSource fun entry => .all [entry.covering c a,entry.informed c a],
  c.foreignPath coverSource fun entry => .all [entry.covering c a,entry.informed c a]]

def Case.permittedUnderSection651t (c : Case) (a : Act) : Guard :=
  .all [a.inScope c.context c.completion c.currentVersionApplies,c.sameRouteConditions a]

def Case.prohibitedUnderSection651t (c : Case) (a : Act) : Guard :=
  .all [a.inScope c.context c.completion c.currentVersionApplies,.deny (c.sameRouteConditions a)]

end GermanLegalLean.BGB.TravelPrepaymentAndReturn
