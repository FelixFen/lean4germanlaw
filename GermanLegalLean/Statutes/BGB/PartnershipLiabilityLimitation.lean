import GermanLegalLean.Statutes.BGB.PartnershipLiquidationEnd
import GermanLegalLean.Statutes.BGB.Deadlines

namespace GermanLegalLean.BGB.PartnershipLiabilityLimitation

open PartnershipFormationAndSeat (Company Ref Registration followsOrSameEvent)
open PartnershipLiquidationBasis (MemberAt)
open PartnershipLiquidationEnd (ExtinctionEvidence)
open PaidBusinessManagement (chronology fact gap)
open PerformanceBreach (Occurrence)
open Obligations (Datum)
open Deadlines (Date)

abbrev fiveYearsSource := "bgb.739.1.1.five-year-special-limitation-after-company-extinction"
abbrev shorterCompanySource := "bgb.739.1.1.shorter-company-limitation-limits-partner-liability"
abbrev knowledgeSource := "bgb.739.2.1.limitation-begins-on-creditor-knowledge-of-extinction"
abbrev registrySource := "bgb.739.2.1.extinction-registration-can-start-limitation"
abbrev renewalSource := "bgb.739.3.1.company-renewal-affects-members-at-extinction"
abbrev negotiationSource := "bgb.739.3.1.suspension-under-section-203-affects-members-at-extinction"
abbrev lawsuitSource := "bgb.739.3.1.suspension-under-section-204-affects-members-at-extinction"
abbrev restraintSource := "bgb.739.3.1.suspension-under-section-205-affects-members-at-extinction"
abbrev forceSource := "bgb.739.3.1.suspension-under-section-206-affects-members-at-extinction"

structure LiabilityClaim where
  company : Ref
  companyDebt : String
  claimAgainstPartner : String
  liablePartner : String
  creditor : String
  qualifyingIndividualLiabilityFromSameCompanyDebt : Evidence := .unknown
  currentLawAppliesToThisLiability : Evidence := .unknown
  deriving Repr

def LiabilityClaim.bound (r : LiabilityClaim) (c : Company) (source : String) : Guard := .all [
  .check "Persönliche Inanspruchnahme, zugrunde liegende Gesellschaftsverbindlichkeit und Gläubiger sind genau derselben Gesellschaft zugeordnet"
    (r.company == c.formation.ref && !r.companyDebt.isEmpty && !r.claimAgainstPartner.isEmpty && !r.liablePartner.isEmpty &&
      !r.creditor.isEmpty && r.creditor != r.liablePartner),
  fact source "Die gegen diesen Gesellschafter erhobene konkrete Forderung folgt rechtlich aus der festgestellten Verbindlichkeit der Gesellschaft"
    r.qualifyingIndividualLiabilityFromSameCompanyDebt,
  fact source "Die gepinnte Fassung ist auf diese konkrete Haftung zeitlich anwendbar" r.currentLawAppliesToThisLiability]

structure DatedMoment where
  occurred : Occurrence
  day : Date
  legallyAssignedCalendarDay : Evidence := .unknown
  deriving Repr

def DatedMoment.checked (m : DatedMoment) (c : Company) (source : String) : Guard := .all [
  .check "Konkreter datierter Vorgang ist individuell identifiziert" !m.occurred.name.isEmpty,
  m.occurred.observed c.formation.asOf "Das konkret bezeichnete Ereignis ist bis zur abgeschlossenen Prüfung tatsächlich eingetreten" [source],
  fact source "Dieses gültige Kalenderdatum gehört genau zum rechtlich maßgeblichen Ereignis in seinem örtlichen Zeitbezug"
    m.legallyAssignedCalendarDay]

structure CreditorKnowledge where
  company : Ref
  extinctionEvent : String
  creditor : String
  personalClaim : String
  acquired : DatedMoment
  actuallyLearnedCompletedExtinction : Evidence := .unknown
  firstLegallyRelevantKnowledge : Evidence := .unknown
  afterExtinctionAtSharedMarker : Evidence := .unknown
  deriving Repr

def CreditorKnowledge.applies (x : CreditorKnowledge) (r : LiabilityClaim) (e : ExtinctionEvidence) (c : Company) : Guard :=
  if x.company != r.company || x.extinctionEvent != e.event.name || x.creditor != r.creditor || x.personalClaim != r.claimAgainstPartner then
    gap knowledgeSource "Erste positive Kenntnis betrifft nicht die Inhaberin und genau das Erlöschen dieser Gesellschaft für diese Forderung"
  else .all [x.acquired.checked c knowledgeSource,
    chronology knowledgeSource [c.formation.founded,e.event,x.acquired.occurred],
    followsOrSameEvent knowledgeSource "Die Kenntnis gehört zeitlich zum konkret bereits erfolgten Erlöschen"
      e.event x.acquired.occurred x.afterExtinctionAtSharedMarker,
    fact knowledgeSource "Die konkret bezeichnete Gläubigerin erlangte Kenntnis vom tatsächlichen Erlöschen der Gesellschaft"
      x.actuallyLearnedCompletedExtinction]

structure ExtinctionRegistration where
  company : Ref
  extinctionEvent : String
  existingRegisterPosition : Registration
  recorded : DatedMoment
  actuallyRecordsThisExtinction : Evidence := .unknown
  firstLegallyEffectiveEntryOfThisExtinction : Evidence := .unknown
  recordedAfterExtinctionAtSharedMarker : Evidence := .unknown
  recordedAfterPriorRegistrationAtSharedMarker : Evidence := .unknown
  deriving Repr

def ExtinctionRegistration.applies (x : ExtinctionRegistration) (e : ExtinctionEvidence) (c : Company) : Guard :=
  if x.company != c.formation.ref || x.extinctionEvent != e.event.name || x.existingRegisterPosition.ref != c.formation.ref then
    gap registrySource "Registervorgang betrifft nicht das nachgewiesene Erlöschen dieser Gesellschaft"
  else .all [
    x.existingRegisterPosition.identified c.formation .society registrySource,
    x.recorded.checked c registrySource,
    chronology registrySource [c.formation.founded,e.event,x.existingRegisterPosition.entered,x.recorded.occurred],
    PaidBusinessManagement.ordered registrySource "Eintragung des Erlöschens folgt der zuvor wirksam gewordenen Gesellschaftsregistereintragung"
      x.existingRegisterPosition.entered x.recorded.occurred x.recordedAfterPriorRegistrationAtSharedMarker,
    followsOrSameEvent registrySource "Die Eintragung ist zeitlich dem vollendeten Erlöschen derselben Gesellschaft zugeordnet"
      e.event x.recorded.occurred x.recordedAfterExtinctionAtSharedMarker,
    fact registrySource "Das Erlöschen gerade dieser Gesellschaft ist im konkret zugeordneten Gesellschaftsregister tatsächlich wirksam eingetragen"
      x.actuallyRecordsThisExtinction]

structure LimitationStart where
  extinction : ExtinctionEvidence
  through : Tick
  knowledge : Datum (Option CreditorKnowledge)
  register : Datum (Option ExtinctionRegistration)
  checkedKnowledgeThrough : Datum Tick := .unknown
  checkedRegistrationThrough : Datum Tick := .unknown
  deriving Repr

private def ignoreWrongOccurrence (source : String) (verified : Guard) (next : Guard) : Guard :=
  if verified.established then .all [verified,next]
  else if verified.established false then gap source "Der vorgelegte Einzelvorgang klärt ein anderes rechtlich maßgebliches früheres Ereignis nicht"
  else verified

private def byCompletion (checked : Datum Tick) (c : Company) (time : Tick) (source : String) (next : Guard) : Guard :=
  checked.checked "Für den Beginn fachlich vollständig geprüfte frühere Ereignisgeschichte" [source] fun last =>
    if last ≥ time && last ≤ c.formation.asOf then next else gap source "Für eine Aussage über den ersten Zeitpunkt reicht die geprüfte Geschichte noch nicht aus"

private def latestTrigger (dated : DatedMoment) (checked : Datum Tick) (c : Company) (atTime : Tick) (source : String) (first : Evidence) : Guard :=
  if dated.occurred.atTime ≤ atTime then dated.occurred.observed atTime "Die konkret bewiesene Tatsache ist spätestens zur untersuchten Zeit eingetreten" [source]
  else if first == .yes then .deny (fact source "Der erste nachgewiesene Auslöser dieser Art liegt später als der Prüfzeitpunkt" .yes)
  else if first == .disputed then fact source "Ein früherer Auslöser ist streitig" .disputed
  else byCompletion checked c atTime source .bottom

private def firstDateIsConsistent (x y : DatedMoment) : Bool :=
  if x.occurred.atTime == y.occurred.atTime then x.day == y.day
  else if x.occurred.atTime < y.occurred.atTime then compare x.day y.day != .gt
  else compare y.day x.day != .gt

private def LimitationStart.matchedKnowledge (x : LimitationStart) (r : LiabilityClaim) (c : Company) : Option CreditorKnowledge :=
  match x.knowledge with
  | .found (some k) => if (k.applies r x.extinction c).established then some k else none
  | _ => none

private def LimitationStart.matchedEntry (x : LimitationStart) (c : Company) : Option ExtinctionRegistration :=
  match x.register with
  | .found (some l) => if (l.applies x.extinction c).established then some l else none
  | _ => none

private def triggersConsistent (known : Option CreditorKnowledge) (entered : Option ExtinctionRegistration) : Guard :=
  match known,entered with
  | some k,some l => .all [chronology knowledgeSource [k.acquired.occurred,l.recorded.occurred,l.existingRegisterPosition.entered],
    (if firstDateIsConsistent k.acquired l.recorded then .top else fact knowledgeSource
      "Die kalenderbezogenen Einordnungen der geprüften Auslöser widersprechen ihrer festgestellten Reihenfolge" .disputed)]
  | _,_ => .top

def LimitationStart.byThisDate (x : LimitationStart) (r : LiabilityClaim) (c : Company) : Guard :=
  let consistent := triggersConsistent (x.matchedKnowledge r c) (x.matchedEntry c)
  if !consistent.established then consistent
  else .all [r.bound c knowledgeSource,x.extinction.confirmed c x.through knowledgeSource,
    .any [
      x.knowledge.checked "Ereignisse zur Kenntnis gerade der Gläubigerin" [knowledgeSource] fun
        | none => byCompletion x.checkedKnowledgeThrough c x.through knowledgeSource .bottom
        | some k => ignoreWrongOccurrence knowledgeSource (k.applies r x.extinction c)
            (latestTrigger k.acquired x.checkedKnowledgeThrough c x.through knowledgeSource k.firstLegallyRelevantKnowledge),
      x.register.checked "Ereignisse der tatsächlichen Eintragung des Erlöschens" [registrySource] fun
        | none => byCompletion x.checkedRegistrationThrough c x.through registrySource .bottom
        | some l => ignoreWrongOccurrence registrySource (l.applies x.extinction c)
            (latestTrigger l.recorded x.checkedRegistrationThrough c x.through registrySource l.firstLegallyEffectiveEntryOfThisExtinction)]]

private def firstEvidence (source label : String) (e : Evidence) : Guard :=
  if e == .no then gap source "Anderer früherer rechtlicher Auslöser ist für den genauen Verjährungsbeginn zu ermitteln"
  else fact source label e

private def considerFirst (source : String) (through : Tick) (m : DatedMoment) (certified : Guard) (next : DatedMoment → Guard) : Guard :=
  if !certified.established then certified
  else .all [certified,m.occurred.observed through "Der erste rechtlich maßgebliche Auslöser ist bereits eingetreten" [source],next m]

def LimitationStart.withFirst (x : LimitationStart) (r : LiabilityClaim) (c : Company) (next : DatedMoment → Guard) : Guard :=
  let base := Guard.all [r.bound c knowledgeSource,x.extinction.confirmed c x.through knowledgeSource]
  if !base.established then base
  else
    let known := x.matchedKnowledge r c
    let entered := x.matchedEntry c
    let dates := triggersConsistent known entered
    if !dates.established then dates
    else .all [base,
      match known, entered with
      | some k,some l =>
        if k.acquired.occurred.atTime ≤ l.recorded.occurred.atTime then
          considerFirst knowledgeSource x.through k.acquired (.all [
            firstEvidence knowledgeSource "Die bestätigte Kenntnis war die erste rechtlich maßgebliche Kenntnis" k.firstLegallyRelevantKnowledge,
            (if l.firstLegallyEffectiveEntryOfThisExtinction == .yes then .top else byCompletion x.checkedRegistrationThrough c k.acquired.occurred.atTime registrySource .top)]) next
        else considerFirst registrySource x.through l.recorded (.all [
          firstEvidence registrySource "Die bestätigte Eintragung war die erste rechtlich wirksame Eintragung des Erlöschens" l.firstLegallyEffectiveEntryOfThisExtinction,
          (if k.firstLegallyRelevantKnowledge == .yes then .top else byCompletion x.checkedKnowledgeThrough c l.recorded.occurred.atTime knowledgeSource .top)]) next
      | some k,none => considerFirst knowledgeSource x.through k.acquired (.all [
        firstEvidence knowledgeSource "Die bestätigte Kenntnis war die erste rechtlich maßgebliche Kenntnis" k.firstLegallyRelevantKnowledge,
        (match x.register with
        | .found none => byCompletion x.checkedRegistrationThrough c k.acquired.occurred.atTime registrySource .top
        | .disputed => fact registrySource "Mögliche frühere Eintragung des Erlöschens ist streitig" .disputed
        | _ => gap registrySource "Vor der Kenntnis ist eine wirksame Eintragung des Erlöschens noch nicht ausgeschlossen")]) next
      | none,some l => considerFirst registrySource x.through l.recorded (.all [
        firstEvidence registrySource "Die bestätigte Eintragung war die erste rechtlich wirksame Eintragung des Erlöschens" l.firstLegallyEffectiveEntryOfThisExtinction,
        (match x.knowledge with
        | .found none => byCompletion x.checkedKnowledgeThrough c l.recorded.occurred.atTime knowledgeSource .top
        | .disputed => fact knowledgeSource "Mögliche frühere Kenntnis des Gläubigers ist streitig" .disputed
        | _ => gap knowledgeSource "Vor der Registereintragung ist positive Kenntnis des Gläubigers noch nicht ausgeschlossen")]) next
      | none,none => match x.knowledge,x.register with
        | .found none,.found none => byCompletion x.checkedKnowledgeThrough c x.through knowledgeSource
            (byCompletion x.checkedRegistrationThrough c x.through registrySource
              (.deny (fact knowledgeSource "Vollständige Kenntnis- und Eintragungsakten weisen bis zum Zeitpunkt keinen Auslöser aus" .yes)))
        | .disputed,_ | _,.disputed => fact knowledgeSource "Ein erster Auslöser für diese Verjährung ist streitig" .disputed
        | _,_ => gap knowledgeSource "Der erste Eintritt rechtlich maßgeblicher Kenntnis oder Eintragung ist noch nicht verlässlich bestimmt"]

structure PersonalTitle where
  company : Ref
  debt : String
  claim : String
  liablePartner : String
  creditor : String
  effectiveTitle : Occurrence
  isValidTitleForThisPersonalClaim : Evidence := .unknown
  titleBeforeSpecialStartAtSharedMarker : Evidence := .unknown
  earlierTitlesRuledOutForThisClaim : Evidence := .unknown
  deriving Repr

def PersonalTitle.doesNotReplaceSpecialTerm (t : PersonalTitle) (r : LiabilityClaim) (m : DatedMoment) (c : Company) : Guard :=
  if t.company != r.company || t.debt != r.companyDebt || t.claim != r.claimAgainstPartner || t.liablePartner != r.liablePartner || t.creditor != r.creditor then
    gap fiveYearsSource "Titulierung muss genau dem persönlichen Anspruch in dieser Haftungsbeziehung zugeordnet sein"
  else .all [
    .check "Behaupteter persönlicher Titel ist konkret bezeichnet" !t.effectiveTitle.name.isEmpty,
    t.effectiveTitle.observed c.formation.asOf "Die persönliche Forderung ist nachweislich individuell tituliert worden" [fiveYearsSource],
    chronology fiveYearsSource [c.formation.founded,t.effectiveTitle,m.occurred],
    fact fiveYearsSource "Der Titel stellt genau den geprüften persönlichen Anspruch gegen den Gesellschafter fest" t.isValidTitleForThisPersonalClaim,
    (if t.effectiveTitle.atTime < m.occurred.atTime then .deny (fact fiveYearsSource "Die persönliche Forderung war bereits vor dem möglichen Sonderverjährungsbeginn tituliert" .yes)
     else if t.effectiveTitle.atTime == m.occurred.atTime then .all [
       .deny (fact fiveYearsSource "Der Titel war bei gleicher Zeitmarke im Moment des möglichen Sonderverjährungsbeginns bereits wirksam"
         t.titleBeforeSpecialStartAtSharedMarker),
       fact fiveYearsSource "Andere frühere persönliche Titel sind für genau diese Forderung ausgeschlossen" t.earlierTitlesRuledOutForThisClaim]
     else fact fiveYearsSource "Es ist kein älterer Titel für die persönlich in Anspruch genommene Person festgestellt"
       t.earlierTitlesRuledOutForThisClaim)]

structure PeriodQuery where
  clock : LimitationStart
  title : Datum (Option PersonalTitle)
  titleFileCompleteThrough : Datum Tick := .unknown
  deriving Repr

def PeriodQuery.withCalendarEnd (r : PeriodQuery) (claim : LiabilityClaim) (c : Company) (next : Date → Guard) : Guard :=
  r.clock.withFirst claim c fun start => .all [
    r.title.checked "Persönlicher Titel für die exakt zugeordnete Forderung vor dem Sonderverjährungsbeginn" [fiveYearsSource] fun
      | none => byCompletion r.titleFileCompleteThrough c start.occurred.atTime fiveYearsSource .top
      | some proof => proof.doesNotReplaceSpecialTerm claim start c,
    (match Deadlines.periodEnd start.day .event (.years 5) with
    | .ok result => next result.lastDay
    | .error _ => gap fiveYearsSource "Die Kalendergrenze dieses dokumentierten Auslösers konnte nicht bestimmt werden")]

structure CompanyPeriod where
  company : Ref
  companyDebt : String
  asOf : Tick
  earliestLegallyEffectiveEnd : Datum Date
  limitationGovernsExactlyThisDebt : Evidence := .unknown
  bothTimeCalculationsComparable : Evidence := .unknown
  legalCorrectionOfSpecialCalendarEnd : Datum (Option Date) := .unknown
  deriving Repr

def CompanyPeriod.withEnd (e : CompanyPeriod) (r : PeriodQuery) (claim : LiabilityClaim) (c : Company) (next : Date → Guard) : Guard :=
  if e.company != claim.company || e.companyDebt != claim.companyDebt || e.asOf != r.clock.through then
    gap shorterCompanySource "Das Fristende ist für genau dieselbe Gesellschaftsforderung und denselben Bewertungszeitpunkt festzustellen"
  else .all [
    fact shorterCompanySource "Der individuell ermittelte Verjährungsstatus gilt genau für diese zugrunde liegende Gesellschaftsforderung"
      e.limitationGovernsExactlyThisDebt,
    e.earliestLegallyEffectiveEnd.checked "Rechtlich ermittelter letzter Tag der Frist gegen diese Gesellschaft" [shorterCompanySource] fun debtEnd =>
      r.withCalendarEnd claim c fun calendarSpecialEnd =>
        let comparable := fact shorterCompanySource
          "Beide Fristgrenzen sind für dieselbe Rechtsfrage rechtlich vergleichbar und etwaige Fristverschiebungen sind berücksichtigt"
          e.bothTimeCalculationsComparable
        if !comparable.established then comparable
        else .all [comparable,e.legalCorrectionOfSpecialCalendarEnd.checked
          "Rechtlich geprüfte zusätzliche Verschiebung der rechnerischen Fünfjahresgrenze oder ausdrücklich fehlende Verschiebung" [shorterCompanySource] fun
            | none => next (if (compare debtEnd calendarSpecialEnd) == .gt then calendarSpecialEnd else debtEnd)
            | some specialEnd => next (if (compare debtEnd specialEnd) == .gt then specialEnd else debtEnd)]]

inductive ChangingEvent where | renewal | negotiating | proceedings | deferral | forceMajeure
  deriving BEq, Repr

def ChangingEvent.source : ChangingEvent → String
  | .renewal => renewalSource | .negotiating => negotiationSource | .proceedings => lawsuitSource
  | .deferral => restraintSource | .forceMajeure => forceSource

structure TransferOfEarlierEffect where
  successor : Ref
  companyDebt : String
  earlierResponsibleParty : String
  oldEffect : String
  adopted : Occurrence
  appliesToThisSuccessorDebt : Evidence := .unknown
  afterFormationAtSharedMarker : Evidence := .unknown
  deriving Repr

structure CompanyLimitationEffect where
  company : Ref
  debt : String
  creditor : String
  extinctionEvent : String
  modification : ChangingEvent
  event : Occurrence
  membershipAtExtinction : MemberAt
  effectLegallyAppliesToCompanyDebt : Evidence := .unknown
  earlierContinuation : Datum (Option TransferOfEarlierEffect) := .unknown
  effectAfterFormationAtSharedMarker : Evidence := .unknown
  deriving Repr

def CompanyLimitationEffect.attributedToExistingSociety (x : CompanyLimitationEffect) (c : Company) (e : ExtinctionEvidence)
    (atTime : Tick) (s : String) : Guard :=
  if c.formation.founded.atTime ≤ x.event.atTime then
    followsOrSameEvent s "Der konkrete Auslöser der Verjährungswirkung ist der tatsächlich bestehenden Gesellschaft zugeordnet"
      c.formation.founded x.event x.effectAfterFormationAtSharedMarker
  else x.earlierContinuation.checked "Rechtlich belegter Fortbestand einer vor Gründung entstandenen Einwirkung auf genau diese Schuld" [s] fun
    | none => .check "Eine der Gesellschaft zuzurechnende Verjährungswirkung kann hier nicht vor ihrer Gründung erstmals entstehen" false
    | some transfer => .all [
      .check "Die vor Gründung wirkende Verjährungseinwirkung betrifft genau die rechtlich auf diese Schuldnerin übertragene Schuld"
        (transfer.successor == c.formation.ref && transfer.companyDebt == x.debt && transfer.oldEffect == x.event.name &&
          !transfer.earlierResponsibleParty.isEmpty && transfer.earlierResponsibleParty != c.formation.ref.company && !transfer.adopted.name.isEmpty),
      transfer.adopted.observed atTime "Die ausdrücklich bezeichnete rechtliche Übernahme ist tatsächlich wirksam geworden" [s],
      chronology s [c.formation.founded,e.event,x.event,transfer.adopted],
      followsOrSameEvent s "Übernahme ist der wirksamen Gründung derselben Gesellschaft zugeordnet"
        c.formation.founded transfer.adopted transfer.afterFormationAtSharedMarker,
      fact s "Auf die identische konkrete Schuld bezogene frühere Wirkung gilt kraft festgestellter rechtlicher Kontinuität auch für diese Gesellschaft"
        transfer.appliesToThisSuccessorDebt]

def CompanyLimitationEffect.alsoAppliesToPartner (x : CompanyLimitationEffect) (claim : LiabilityClaim) (e : ExtinctionEvidence)
    (c : Company) (atTime : Tick) (q : ChangingEvent) : Guard :=
  let s := q.source
  if x.company != c.formation.ref || x.debt != claim.companyDebt || x.creditor != claim.creditor ||
      x.extinctionEvent != e.event.name || x.membershipAtExtinction.person != claim.liablePartner then
    gap s "Verjährungseinwirkung und persönliche Haftung müssen genau derselben Gesellschaftsverbindlichkeit und dem konkret betroffenen Gesellschafter zugeordnet sein"
  else .all [claim.bound c s,e.confirmed c atTime s,
    .check "Behauptete Verjährungseinwirkung ist individuell und rechtlich korrekt bezeichnet" (x.modification == q && !x.event.name.isEmpty),
    x.event.observed atTime "Konkret ermittelter Auslöser der Hemmung oder des Neubeginns ist festgestellt" [s],
    chronology s [c.formation.founded,e.event,x.event],
    x.attributedToExistingSociety c e atTime s,
    x.membershipAtExtinction.atMarker c e.event.atTime s,
    fact s "Genau diese Änderung wirkt bereits tatsächlich auf die Verjährung des Anspruchs gegen die Gesellschaft"
      x.effectLegallyAppliesToCompanyDebt]

end GermanLegalLean.BGB.PartnershipLiabilityLimitation
