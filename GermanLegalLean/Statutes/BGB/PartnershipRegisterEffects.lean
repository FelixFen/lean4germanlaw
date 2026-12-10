import GermanLegalLean.Statutes.BGB.PartnershipRegistration

namespace GermanLegalLean.BGB.PartnershipRegisterEffects

open PartnershipFormationAndSeat PartnershipRegistration
open PaidBusinessManagement (fact gap chronology ordered)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev contentsSource := "bgb.707a.1.1.register-content-only-section-707-2-1-through-3"
abbrev memberEntrySource := "bgb.707a.1.2.society-listed-as-partner-ordinarily-only-after-own-registration"
abbrev suffixSource := "bgb.707a.2.1.registered-society-must-carry-designation-or-egbr"
abbrev limitedSource := "bgb.707a.2.2.name-identifies-liability-limit-without-liable-natural-partner"
abbrev publicitySource := "bgb.707a.3.1.hgb-register-publicity-corresponding-application"
abbrev noMerchantSource := "bgb.707a.3.1.absence-of-merchant-status-excluded-from-publicity"
abbrev commercialSource := "bgb.707a.3.2.commercial-registration-duty-unaffected"
abbrev deletionSource := "bgb.707a.4.1.deletion-only-under-general-rules-after-entry"
abbrev namesReferenceSource := "bgb.707b.0.1.1.name-selection-and-protection-hgb-reference"
abbrev registryReferenceSource := "bgb.707b.0.1.2.register-treatment-and-maintenance-hgb-reference"
abbrev branchReferenceSource := "bgb.707b.0.1.3.branch-office-hgb-reference"
abbrev branchExemptionSource := "bgb.707b.0.1.3.branch-office-does-not-have-to-be-registered"

structure EntryContents where
  registration : Registration
  filed : Filing
  copiedToRegister : Disclosure
  exactlyTheReportedDataInThisEntry : Evidence := .unknown
  registrationFollowsActualFilingAtSharedMarker : Evidence := .unknown
  deriving Repr

def EntryContents.containsRequiredDetails (a : EntryContents) (c : Company) (seat : SeatReview) : Guard := .all [
  a.registration.identified c.formation .society contentsSource,
  a.filed.receivedAt c contentsSource fun reached => .all [
    chronology contentsSource [c.formation.founded,reached,a.registration.entered],
    followsOrSameEvent contentsSource "Die konkret geprüfte Eintragung folgt dem zugeordneten Anmeldevorgang"
      reached a.registration.entered a.registrationFollowsActualFilingAtSharedMarker],
  a.copiedToRegister.statesAllPublicDetails a.filed c seat,
  fact contentsSource "Genau diese Angaben waren in dem bezeichneten Registereintrag tatsächlich enthalten"
    a.exactlyTheReportedDataInThisEntry]

structure MemberEntry where
  hostCompany : Ref
  participant : Ref
  motion : Occurrence
  actuallyRequestsListingAsPartner : Evidence := .unknown
  hostIsSocietyUnderBgb : Evidence := .unknown
  deriving Repr

def MemberEntry.ordinaryRequirement (m : MemberEntry) (p : Company) : Guard := .all [
  p.canHoldRightsAndDebts m.motion.atTime,m.hostCompany.identified,
  .check "Die Gesellschaft ist als konkrete Gesellschafterin einer anderen Gesellschaft einzutragen"
    (m.participant == p.formation.ref && m.participant.company != m.hostCompany.company && !m.motion.name.isEmpty),
  m.motion.observed p.formation.asOf "Konkreter Eintragungsvorgang als Gesellschafterin ist bezeichnet" [memberEntrySource],
  fact memberEntrySource "Angemeldeter Registergegenstand ist wirklich diese Gesellschaft in der Rolle als Gesellschafterin" m.actuallyRequestsListingAsPartner,
  fact memberEntrySource "Es handelt sich um die unmittelbare Eintragung als Gesellschafterin einer anderen GbR" m.hostIsSocietyUnderBgb]

def MemberEntry.ownRegistrationCondition (m : MemberEntry) (p : Company) (a : RegisterReview) : Guard := .all [
  m.ordinaryRequirement p,a.activeAt p.formation .society m.motion.atTime memberEntrySource]

structure NameUse where
  ref : Ref
  atTime : Tick
  nameUsed : Datum String
  actualNameAtThisTime : Evidence := .unknown
  deriving Repr

def NameUse.mustCarrySuffix (n : NameUse) (c : Company) (r : RegisterReview) : Guard := .all [
  c.canHoldRightsAndDebts n.atTime,
  .check "Namensgebrauch betrifft die konkret im Gesellschaftsregister eingetragene Gesellschaft" (n.ref == c.formation.ref),
  r.activeAt c.formation .society n.atTime suffixSource]

private def hasLiteralSuffix (name suffix : String) : Bool :=
  name.toList.reverse.take suffix.toList.length == suffix.toList.reverse

def NameUse.usesCorrectSuffix (n : NameUse) (c : Company) (r : RegisterReview) : Guard := .all [
  n.mustCarrySuffix c r,
  fact suffixSource "Angabe bezieht sich auf den tatsächlichen Namensgebrauch in der geprüften Phase" n.actualNameAtThisTime,
  n.nameUsed.checked "Name, unter dem die eingetragene Gesellschaft tatsächlich auftritt" [suffixSource] fun name =>
    .check "Tatsächlicher Name führt den gesetzlichen Zusatz eGbR oder eingetragene Gesellschaft bürgerlichen Rechts"
      (hasLiteralSuffix name " eGbR" || hasLiteralSuffix name " eingetragene Gesellschaft bürgerlichen Rechts")]

structure LiabilityRow where
  person : String
  naturalPerson : Evidence := .unknown
  liableAsThisCompanysPartner : Evidence := .unknown
  deriving Repr

structure LiabilityNameReview where
  naming : NameUse
  roster : Members
  liabilities : List LiabilityRow
  designationInActualNameIndicatesLimitation : Evidence := .unknown
  deriving Repr

def LiabilityNameReview.mustMark (a : LiabilityNameReview) (c : Company) (r : RegisterReview) : Guard := .all [
  a.naming.mustCarrySuffix c r,
  a.roster.matches c.formation a.naming.atTime limitedSource,
  .check "Haftungsprüfung umfasst genau alle zur selben Zeit beteiligten Gesellschafter"
    (reportCovers a.roster.people (a.liabilities.map (·.person))),
  .deny (.any (a.liabilities.map fun row => .all [
    fact limitedSource "Diese Person ist rechtlich eine natürliche Person" row.naturalPerson,
    fact limitedSource "Die konkret bezeichnete Person haftet als Gesellschafterin dieser Gesellschaft" row.liableAsThisCompanysPartner]))]

def LiabilityNameReview.marksLiability (a : LiabilityNameReview) (c : Company) (r : RegisterReview) : Guard := .all [
  a.mustMark c r,
  fact limitedSource "Die konkrete Bezeichnung im tatsächlich geführten Namen kennzeichnet die Haftungsbeschränkung"
    a.designationInActualNameIndicatesLimitation]

inductive RegisterFactKind where
  | seat | representation | membership | name | address | lackOfMerchantStatus
  | insolvency (actuallyWithinSection32Paragraph1 : Evidence) | other (legalBasis : String)
  deriving Repr

structure FactPhase where
  event : Occurrence
  definitelyFirstEffectiveEntryOrRelease : Evidence := .unknown
  alreadyLegallyEffectiveAtSharedMarker : Evidence := .unknown
  deriving Repr

structure PublicityFacts where
  ref : Ref
  factId : String
  thirdParty : String
  issue : RegisterFactKind
  action : Occurrence
  entry : Datum (Option FactPhase)
  publication : Datum (Option FactPhase)
  requiredToEnterForThisSociety : Evidence := .unknown
  appliesToThisThirdPartyTransaction : Evidence := .unknown
  correctBranchCourtWhereRequired : Evidence := .unknown
  entryMatchesReality : Evidence := .unknown
  thirdKnewActualFact : Evidence := .unknown
  thirdKnewOrShouldHaveKnownActualFact : Evidence := .unknown
  thirdKnewInaccuracy : Evidence := .unknown
  withinFifteenDaysLegallyCalculatedForPublicationAndAction : Evidence := .unknown
  thirdProvesIgnoranceAndNoReasonToKnow : Evidence := .unknown
  publicationFollowedEntryAtSharedMarker : Evidence := .unknown
  deriving Repr

def PublicityFacts.scope (p : PublicityFacts) (c : Company) (a : RegisterReview) (source : String) : Guard := .all [
  c.canHoldRightsAndDebts p.action.atTime,
  .check "Registertatsache und Drittgeschäft sind bei genau dieser Gesellschaft eindeutig zugeordnet"
    (p.ref == c.formation.ref && !p.factId.isEmpty && !p.thirdParty.isEmpty && p.thirdParty != p.ref.company && !p.action.name.isEmpty),
  p.action.observed c.formation.asOf "Rechtshandlung des konkret betroffenen Dritten ist belegt" [source],
  a.activeAt c.formation .society p.action.atTime source,
  fact source "Die Rechtswirkung der konkreten Registertatsache betrifft gerade diese Rechtshandlung eines Dritten"
    p.appliesToThisThirdPartyTransaction]

def PublicityFacts.excludesMerchantAbsence (p : PublicityFacts) (c : Company) (a : RegisterReview) : Guard := .all [
  p.scope c a noMerchantSource,
  .check "Konkret geltend gemachte Registertatsache ist das Fehlen der Kaufmannseigenschaft"
    (match p.issue with | .lackOfMerchantStatus => true | _ => false)]

def PublicityFacts.governing (p : PublicityFacts) (c : Company) (a : RegisterReview) : Guard := .all [
  p.scope c a publicitySource,
  (match p.issue with
   | .lackOfMerchantStatus => .deny (fact noMerchantSource "Fehlende Kaufmannseigenschaft nimmt ausdrücklich nicht an der Registerpublizität teil" .yes)
   | .insolvency covered => .deny (fact registryReferenceSource "Diese konkrete insolvenzbezogene Registertatsache fällt unter den Publizitätsausschluss des § 32 Abs. 2 HGB" covered)
   | .other basis => .check "Rechtsgrund der behaupteten registerpflichtigen Tatsache ist konkret bezeichnet" !basis.isEmpty
   | _ => .top),
  fact publicitySource "Die tatsächliche Eintragung gerade dieser Rechtsfrage war im Interesse der bezeichneten Gesellschaft gesetzlich vorgesehen"
    p.requiredToEnterForThisSociety,
  fact publicitySource "Das rechtlich maßgebliche Register und bei einschlägiger Zweigniederlassung ihr Gericht sind korrekt bestimmt"
    p.correctBranchCourtWhereRequired]

def PublicityFacts.phaseBeforeAction (p : PublicityFacts) (c : Company) (recorded : Datum (Option FactPhase)) (label : String) : Guard :=
  recorded.checked label [publicitySource] fun
    | none => .bottom
    | some phase =>
      let existence := phase.event.observed c.formation.asOf label [publicitySource]
      if !existence.established then
        if existence.established false then gap publicitySource "Der konkret vorgelegte Vorgang entscheidet andere einschlägige Registervorgänge nicht"
        else existence
      else if phase.event.atTime > p.action.atTime then
        if phase.definitelyFirstEffectiveEntryOrRelease == .yes then
          .deny (fact publicitySource "Der nach der Rechtshandlung liegende Vorgang ist der erste rechtlich einschlägige" .yes)
        else if phase.definitelyFirstEffectiveEntryOrRelease == .disputed then
          fact publicitySource "Ein früherer Registervorgang ist streitig" .disputed
        else gap publicitySource "Der spätere Registervorgang entscheidet noch nicht, ob es zuvor einen wirksamen Vorgang gab"
      else if phase.event.atTime == p.action.atTime then
        fact publicitySource "Registervorgang war im konkreten Drittgeschäft bei gleicher Zeitmarke bereits wirksam"
          phase.alreadyLegallyEffectiveAtSharedMarker
      else existence

def PublicityFacts.relevantEvents (p : PublicityFacts) : List Occurrence :=
  let eventOf := fun (value : Datum (Option FactPhase)) => match value with
    | .found (some recorded) => [recorded.event]
    | _ => []
  eventOf p.entry ++ eventOf p.publication

def PublicityFacts.coherent (p : PublicityFacts) (c : Company) (a : RegisterReview) : Guard :=
  let relatedRegistration := match a with
    | .entered entry => if entry.ref == p.ref && entry.register == .society then [entry.entered] else []
    | _ => []
  let known := p.relevantEvents.filter (·.established == .yes)
  let scope := c.formation.founded :: relatedRegistration
  let opposedEntryAndPublication := match p.entry,p.publication with
    | .found none,.found (some publication) => publication.event.established == Evidence.yes
    | _,_ => false
  if opposedEntryAndPublication then
    fact publicitySource "Der fehlende Registereintrag und die tatsächlich festgestellte Bekanntmachung genau dieses Eintrags widersprechen sich"
      .disputed
  else if known.any (fun event => scope.any (fun (origin : Occurrence) => origin.established == Evidence.yes && event.atTime < origin.atTime)) then
    fact publicitySource "Ein als vollzogen bezeichneter Eintrag oder seine Bekanntmachung wird vor der rechtlich maßgeblichen Gründung oder Registereintragung datiert"
      .disputed
  else chronology publicitySource (p.action :: (scope ++ p.relevantEvents))

def PublicityFacts.publishedAndEntered (p : PublicityFacts) (c : Company) (a : RegisterReview) : Guard :=
  let coherent := p.coherent c a
  if !coherent.established then coherent
  else .all [p.phaseBeforeAction c p.entry "Tatsächliche Eintragung der konkreten Registertatsache",
    p.phaseBeforeAction c p.publication "Rechtlich wirksame Bekanntmachung genau dieser eingetragenen Registertatsache",
    match p.entry,p.publication with
    | .found (some entry),.found (some published) =>
      if entry.event.established == .yes && published.event.established == .yes && published.event.atTime < entry.event.atTime then
        fact publicitySource "Die bestätigte Bekanntmachung ist auf einen Zeitpunkt vor der ihr zugeordneten bestätigten Eintragung datiert" .disputed
      else followsOrSameEvent publicitySource "Bekanntmachung ist der zeitlich bereits vollzogenen Eintragung zugeordnet"
        entry.event published.event p.publicationFollowedEntryAtSharedMarker
    | _,_ => .top]

def PublicityFacts.mayNotInvokeUnpublishedFact (p : PublicityFacts) (c : Company) (a : RegisterReview) : Guard := .all [
  p.governing c a,
  .deny (p.publishedAndEntered c a),
  .deny (fact publicitySource "Der konkrete Dritte kannte die tatsächliche registerpflichtige Änderung" p.thirdKnewActualFact)]

def PublicityFacts.protectedWithinGrace (p : PublicityFacts) (c : Company) (a : RegisterReview) : Guard :=
  let knowledge := if (p.thirdProvesIgnoranceAndNoReasonToKnow == .yes &&
      (p.thirdKnewActualFact == .yes || p.thirdKnewOrShouldHaveKnownActualFact == .yes)) ||
      (p.thirdKnewActualFact == .yes && p.thirdKnewOrShouldHaveKnownActualFact == .no) then
    fact publicitySource "Festgestellte Kenntnis und ausreichender Gegenbeweis der Unkenntnis sind widersprüchlich belegt" .disputed
  else .all [
    .deny (fact publicitySource "Der Dritte kannte diese Tatsache oder musste sie kennen" p.thirdKnewOrShouldHaveKnownActualFact),
    .deny (fact publicitySource "Der Dritte kannte die konkrete Tatsache tatsächlich" p.thirdKnewActualFact),
    fact publicitySource "Der Dritte erbringt den rechtlich erforderlichen Beweis für Unkenntnis ohne Kennenmüssen"
      p.thirdProvesIgnoranceAndNoReasonToKnow]
  .all [p.publishedAndEntered c a,
    fact publicitySource "Die Rechtshandlung liegt in der rechtlich zugeordneten Fünfzehntagesgrenze nach Bekanntmachung"
      p.withinFifteenDaysLegallyCalculatedForPublicationAndAction,knowledge]

def PublicityFacts.mustAcceptPublishedFact (p : PublicityFacts) (c : Company) (a : RegisterReview) : Guard := .all [
  p.governing c a,p.publishedAndEntered c a,
  fact publicitySource "Bekannt gemachte Tatsache ist korrekt eingetragen" p.entryMatchesReality,
  .deny (p.protectedWithinGrace c a)]

def PublicityFacts.thirdMayRelyOnInaccuracy (p : PublicityFacts) (c : Company) (a : RegisterReview) : Guard := .all [
  p.governing c a,p.publishedAndEntered c a,
  .deny (fact publicitySource "Bekannt gemachte Tatsache ist korrekt eingetragen" p.entryMatchesReality),
  .deny (fact publicitySource "Der Dritte kannte die konkrete Unrichtigkeit der als solche bekannten Eintragung" p.thirdKnewInaccuracy)]

structure CommercialDuty where
  ref : Ref
  atTime : Tick
  specificDutyUnderHgb106 : Evidence := .unknown
  deriving Repr

def CommercialDuty.maintained (d : CommercialDuty) (c : Company) (a : RegisterReview) : Guard := .all [
  c.canHoldRightsAndDebts d.atTime,
  .check "Handelsregisterpflicht betrifft exakt die im Gesellschaftsregister eingetragene Gesellschaft" (d.ref == c.formation.ref),
  a.activeAt c.formation .society d.atTime commercialSource,
  fact commercialSource "Für diese Gesellschaft ist die Anmeldungspflicht nach § 106 Abs. 1 HGB eigenständig festgestellt" d.specificDutyUnderHgb106]

inductive DeletionGround where
  | underGeneralProvisions (citation : String) (requirementsEstablished : Evidence)
  | unilateralOptOutOnly | unknown | disputed
  deriving Repr

structure DeletionReview where
  ref : Ref
  sought : Occurrence
  entryEffectAtSharedMarker : Evidence := .unknown
  ground : DeletionGround
  deriving Repr

def DeletionReview.allowedGround (d : DeletionReview) (c : Company) (registration : Registration) : Guard := .all [
  registration.identified c.formation .society deletionSource,
  .check "Löschungsvorgang ist dem wirklich eingetragenen Rechtsträger eindeutig zugeordnet" (d.ref == registration.ref && !d.sought.name.isEmpty),
  d.sought.observed c.formation.asOf "Löschung oder konkreter Löschungsantrag ist rechtlich zu beurteilen" [deletionSource],
  chronology deletionSource [c.formation.founded,registration.entered,d.sought],
  followsOrSameEvent deletionSource "Der beantragte Löschungsgrund betrifft diese Gesellschaft zeitlich nach wirksamer Eintragung"
    registration.entered d.sought d.entryEffectAtSharedMarker,
  match d.ground with
  | .unilateralOptOutOnly => .deny (fact deletionSource "Ein freier Widerruf der Eintragung erfüllt keine allgemeine Löschungsvorschrift" .yes)
  | .underGeneralProvisions citation known => .all [.check "Konkrete allgemeine Löschungsregel ist benannt" !citation.isEmpty,
    fact deletionSource s!"Die tatsächlich einschlägigen Voraussetzungen der Löschung nach {citation} wurden für diesen Vorgang festgestellt" known]
  | .unknown => gap deletionSource "Allgemeine gesetzliche Löschungsvorschrift und ihre konkrete Anwendbarkeit"
  | .disputed => fact deletionSource "Einschlägiger Löschungsgrund ist streitig" .disputed]

inductive HgbTarget where
  | section18 | section21 | section22 | section23 | section24 | section30 | section37
  | section8 | section8aParagraph1 | section9Paragraph1Sentence1 | section9Paragraph3 | section9Paragraph4
  | section9Paragraph5 | section9Paragraph6 | section10 | section11 | section12 | section13h | section14 | section16 | section32
  | section13 | section13d
  deriving BEq, Repr

def HgbTarget.source : HgbTarget → String
  | .section18 | .section21 | .section22 | .section23 | .section24 | .section30 | .section37 => namesReferenceSource
  | .section13 | .section13d => branchReferenceSource
  | _ => registryReferenceSource

structure HgbReferenceReview where
  ref : Ref
  target : HgbTarget
  expected : HgbTarget
  atTime : Tick
  preciseConnectedQuestion : String
  deriving Repr

def HgbReferenceReview.isReferenced (q : HgbReferenceReview) (c : Company) (a : RegisterReview) : Guard := .all [
  c.canHoldRightsAndDebts q.atTime,
  .check "Rechtsfrage und die betroffene handelsgesetzliche Vorschrift sind dieser konkreten eingetragenen Gesellschaft zugeordnet"
    (q.ref == c.formation.ref && q.target == q.expected && !q.preciseConnectedQuestion.isEmpty),
  a.activeAt c.formation .society q.atTime q.target.source]

inductive BranchProcedure where
  | firstEntry
  | laterChange (priorBranchRegistration : Occurrence) (changed : Occurrence)
      (identicalBranchActuallyPreviouslyRegistered : Evidence) (legallyRegisterableChange : Evidence) (afterEntryAtSharedMarker : Evidence)
  | unknown | disputed
  deriving Repr

structure BranchRegistration where
  reference : HgbReferenceReview
  branch : String
  correspondingBranchOfThisCompany : Evidence := .unknown
  procedure : BranchProcedure
  deriving Repr

def BranchRegistration.bound (b : BranchRegistration) (c : Company) (a : RegisterReview) : Guard := .all [
  b.reference.isReferenced c a,
  .check "Prüfung betrifft die konkrete Zweigniederlassung in einem der beiden ausdrücklich einbezogenen HGB-Wege"
    (!b.branch.isEmpty && (b.reference.target == .section13 || b.reference.target == .section13d)),
  fact branchExemptionSource "Genau diese Zweigniederlassung gehört tatsächlich zu der eingetragenen Gesellschaft"
    b.correspondingBranchOfThisCompany]

def BranchRegistration.noDutyToApply (b : BranchRegistration) (c : Company) (a : RegisterReview) : Guard := .all [
  b.bound c a,
  match b.procedure with
  | .firstEntry => .top
  | .laterChange .. => .bottom
  | .unknown => gap branchExemptionSource "Erstanmeldung oder Folgeänderung der bereits eingetragenen Zweigniederlassung"
  | .disputed => fact branchExemptionSource "Anmeldungstyp der konkreten Zweigniederlassung ist streitig" .disputed]

def BranchRegistration.laterChangeMustBeFiled (b : BranchRegistration) (c : Company) (a : RegisterReview) : Guard := .all [
  b.bound c a,
  match b.procedure with
  | .laterChange earlier changed bound mustFile shared => .all [
    .check "Änderung und vorherige freiwillige Eintragung betreffen den konkret geprüften Vorgang"
      (!earlier.name.isEmpty && !changed.name.isEmpty && changed.atTime == b.reference.atTime),
    earlier.observed c.formation.asOf "Genau diese Zweigniederlassung war tatsächlich freiwillig eingetragen" [branchReferenceSource],
    changed.observed c.formation.asOf "Konkrete Änderung der zuvor eingetragenen Zweigniederlassung ist eingetreten" [branchReferenceSource],
    chronology branchReferenceSource [c.formation.founded,earlier,changed],
    (if earlier.atTime < c.formation.founded.atTime && earlier.established == .yes then
      fact branchReferenceSource "Angebliche freiwillige Eintragung genau dieser Zweigniederlassung liegt vor der Gründung ihrer Gesellschaft"
        .disputed else .top),
    ordered branchReferenceSource "Die Änderung betrifft gerade die vorher wirksam registrierte Zweigniederlassung" earlier changed shared,
    fact branchReferenceSource "Frühere Eintragung betrifft gerade diese Zweigniederlassung" bound,
    fact branchReferenceSource "Die konkrete Änderung fällt unter die registerpflichtigen Folgetatsachen" mustFile]
  | .firstEntry => .bottom
  | .unknown => gap branchReferenceSource "Frühere freiwillige Eintragung und tatsächliche registerpflichtige Änderung"
  | .disputed => fact branchReferenceSource "Registerpflichtige Folgeänderung ist streitig" .disputed]

end GermanLegalLean.BGB.PartnershipRegisterEffects
