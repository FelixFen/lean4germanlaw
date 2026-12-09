import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.BGB.KinshipAndParentage

private def straightId := "bgb.1589.1.1.straight-line"
private def collateralId := "bgb.1589.1.2.collateral-line"
private def degreeId := "bgb.1589.1.3.birth-count-degree"
private def affinityId := "bgb.1590.1.1.affinity"
private def affinityDegreeId := "bgb.1590.1.2.affinity-degree"
private def affinityAfterMarriageId := "bgb.1590.2.1.affinity-persists"
private def maternityId := "bgb.1591.1.maternity-by-birth"
private def marriageFatherId := "bgb.1592.1.1.married-at-birth"
private def acknowledgmentFatherId := "bgb.1592.1.2.paternity-by-acknowledgment"
private def judicialFatherId := "bgb.1592.1.3.judicial-paternity"
private def deathFatherId := "bgb.1593.1.death-and-300-days"
private def longerPeriodId := "bgb.1593.2.longer-proven-period"
private def newHusbandId := "bgb.1593.3.later-husband-preferred"
private def formerAfterContestId := "bgb.1593.4.former-after-contest"
private def claimFromEffectiveId := "bgb.1594.1.1.effects-claimable"
private def existingFatherId := "bgb.1594.2.1.existing-father"
private def conditionalId := "bgb.1594.3.1.condition-or-time-limit"
private def prenatalId := "bgb.1594.4.1.prenatal"
private def competingProcedureId := "bgb.1594.5.1.pending-competing-procedure"
private def recordedExceptionId := "bgb.1594.5.2.court-record-exception"
private def motherConsentId := "bgb.1595.1.1.mother-consent"
private def deceasedMotherId := "bgb.1595.1.2.deceased-mother"
private def childConsentId := "bgb.1595.2.1.child-consent"
private def consentTimingId := "bgb.1595.3.1.consent-condition-and-timing"
private def alternativeFatherId := "bgb.1595a.1.1.biological-father-replacement"
private def replaceOriginId := "bgb.1595a.1.1.1.eligible-existing-origin"
private def otherFatherConsentId := "bgb.1595a.1.1.2.other-father-consent"
private def replacementAtBirthId := "bgb.1595a.2.1.replacement-back-to-birth"
private def otherFatherTimingId := "bgb.1595a.3.1.other-father-consent-timing"
private def otherFatherDeceasedId := "bgb.1595a.3.2.deceased-other-father"
private def personallyId := "bgb.1596.1.1.personal-declaration"
private def reservationId := "bgb.1596.1.2.consent-reservation"
private def familyForIncapableId := "bgb.1596.2.1.incapable-family-approval"
private def careForIncapableId := "bgb.1596.2.2.care-court-approval"
private def parentApplicationId := "bgb.1596.3.1.mother-and-other-father"
private def childNoCourtId := "bgb.1596.4.1.child-no-court-approval"
private def childUnder14Id := "bgb.1596.4.2.child-under-fourteen"
private def childFrom14Id := "bgb.1596.4.3.child-fourteen-and-over"
private def motherCustodyFictionId := "bgb.1596.4.4.child-consent-fiction"
private def recordingId := "bgb.1597.1.1.public-recording"
private def dispatchId := "bgb.1597.2.1.transmission-of-copies"
private def defectId := "bgb.1598.1.1.listed-defects"
private def agencyConsentId := "bgb.1598.1.2.immigration-consent"
private def fiveYearCureId := "bgb.1598.2.1.five-year-cure"
private def withdrawalTollingId := "bgb.1598.2.2.withdrawal-tolling"
private def suspensiveId := "bgb.1598.2.3.suspensive-effect"
private def consularStartId := "bgb.1598.2.4.consular-start"
private def erroneousNoteId := "bgb.1598.2.4.1.false-consent-note"
private def noInstructionId := "bgb.1598.2.4.2.no-authority-instruction"
private def consularTollingId := "bgb.1598.2.4.consular-tolling"
private def custodialAuthorityId := "bgb.1598.3.1.interim-representation"
private def custodialEndDecisionId := "bgb.1598.3.2.final-decision"
private def custodialEndFictionId := "bgb.1598.3.2.decision-fiction"
private def custodialEndGuardianId := "bgb.1598.3.2.guardian-appointed"
private def clarificationId := "bgb.1598a.1.1.consent-and-tolerance"
private def clarificationFatherId := "bgb.1598a.1.1.1.father-claim"
private def clarificationMotherId := "bgb.1598a.1.1.2.mother-claim"
private def clarificationChildId := "bgb.1598a.1.1.3.child-claim"
private def professionalStandardsId := "bgb.1598a.1.2.scientific-standards"
private def courtReplacementId := "bgb.1598a.2.1.court-replacement-and-tolerance"
private def childWelfareStayId := "bgb.1598a.3.1.welfare-stay"
private def reportAccessId := "bgb.1598a.4.1.report-access"
private def courtReportId := "bgb.1598a.4.2.report-dispute-forum"
private def paternityContestId := "bgb.1599.1.1.paternity-contest-retroactivity"
private def maternityStableId := "bgb.1599.2.1.maternity-not-contestable"

private def fact (source label : String) (evidence : Evidence) : Guard :=
  .fact label evidence [source]

structure Event where
  occurred : Evidence := .unknown
  time : Option Tick := none
  deriving Repr

def Event.known (t : Tick) : Event := { occurred := .yes, time := some t }

private def noEvent : Event := { occurred := .no }

def Event.byCutoff (e : Event) (source label : String) (t : Tick) : Guard :=
  .all [fact source label e.occurred,
    match e.time with
    | some atTime => .check s!"{label} bis zum Bezugszeitpunkt ({atTime} ≤ {t})" (atTime ≤ t)
    | none => fact source (label ++ " · Zeitpunkt") .unknown]

private def preceded (source label : String) (earlier later : Event) : Guard :=
  .all [fact source (label ++ " · früheres Ereignis") earlier.occurred,
    fact source (label ++ " · späteres Ereignis") later.occurred,
    match earlier.time, later.time with
    | some a, some b => .check s!"{label} ({a} < {b})" (a < b)
    | _, _ => fact source (label ++ " · Reihenfolge") .unknown]

structure ParentStep where
  parent : String
  legalParentLink : Evidence
  deriving Repr

/-- A chain starts at a descendant and names each successive legal parent. -/
structure Ancestry where
  descendant : String := ""
  steps : List ParentStep := []
  deriving Repr

def Ancestry.ancestor (p : Ancestry) : String := (p.steps.getLast?).map (·.parent) |>.getD p.descendant

private def pathEdges (source : String) (child : String) : List ParentStep → List Guard
  | [] => []
  | edge :: tail =>
    fact source s!"Rechtliche Eltern-Kind-Beziehung {edge.parent} zu {child}" edge.legalParentLink ::
      pathEdges source edge.parent tail

def Ancestry.support (p : Ancestry) (source : String) : Guard :=
  let persons := p.descendant :: p.steps.map (·.parent)
  .all [.check "Der Abstammungsweg ist nicht leer und wiederholt keine Person"
      (!p.steps.isEmpty && persons.Nodup),
    .all (pathEdges source p.descendant p.steps)]

structure KinshipFacts where
  first : String
  second : String
  straightPath : Ancestry := {}
  sideFirstPath : Ancestry := {}
  sideSecondPath : Ancestry := {}
  noStraightLine : Evidence := .unknown
  mediatingPathVerified : Evidence := .unknown
  deriving Repr

def lineal (f : KinshipFacts) : Guard :=
  let p := f.straightPath
  .all [p.support straightId, .check "Abstammungsweg verbindet die beiden bezeichneten Personen direkt"
    ((p.descendant == f.first && p.ancestor == f.second) ||
      (p.descendant == f.second && p.ancestor == f.first))]

def collateral (f : KinshipFacts) : Guard :=
  let a := f.sideFirstPath
  let b := f.sideSecondPath
  .all [a.support collateralId, b.support collateralId,
    .check "Die Wege der verschiedenen Personen führen zu derselben dritten Person"
      (f.first != f.second && a.descendant == f.first && b.descendant == f.second &&
        a.ancestor == b.ancestor && a.ancestor != f.first && a.ancestor != f.second),
    fact collateralId "Die bezeichneten Personen sind nicht in gerader Linie verwandt" f.noStraightLine,
    .deny (lineal f)]

def linealDegree (f : KinshipFacts) : Nat := f.straightPath.steps.length

def collateralDegree (f : KinshipFacts) : Nat := f.sideFirstPath.steps.length + f.sideSecondPath.steps.length

def relevantDegreePath (f : KinshipFacts) : Guard :=
  fact degreeId "Die belegten Schritte bilden den für den Grad maßgeblichen Vermittlungsweg"
    f.mediatingPathVerified

structure AffinityFacts where
  kinship : KinshipFacts
  otherSpouse : String
  marriageEstablished : Evidence := .unknown
  kinshipWhileMarriage : Evidence := .unknown
  marriageDissolved : Evidence := .unknown
  deriving Repr

def affinityBase (f : AffinityFacts) : Guard :=
  .all [fact affinityId s!"Ehe zwischen {f.kinship.first} und {f.otherSpouse} festgestellt"
      f.marriageEstablished,
    fact affinityId s!"Verwandtschaft zwischen {f.kinship.first} und {f.kinship.second} bestand während dieser Ehe"
      f.kinshipWhileMarriage,
    .check "Der andere Ehegatte ist eine dritte Person"
      (f.otherSpouse != f.kinship.first && f.otherSpouse != f.kinship.second)]

def affinity (f : AffinityFacts) : Guard := .all [affinityBase f, .any [lineal f.kinship, collateral f.kinship]]

def affinityPersists (f : AffinityFacts) : Guard :=
  .all [affinity f, fact affinityAfterMarriageId "Die Ehe ist aufgelöst" f.marriageDissolved]

inductive MeasuredDays where
  | known (days : Nat) | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive LongerConception where
  | noneEstablished | established (days : Nat) | unknown | disputed
  deriving BEq, DecidableEq, Repr

/-- The finding is final at the assessment point. Retroactivity to birth in
    the outcome does not date the decision or finality back to birth. -/
structure ContestFacts where
  basedOnContest : Evidence := .unknown
  familyCourtFinal : Evidence := .unknown
  notBiologicalFather : Evidence := .unknown
  deriving Repr

def finalContestFinding (f : ContestFacts) (source : String) : Guard :=
  .all [fact source "Die Entscheidung erging aufgrund einer Anfechtung" f.basedOnContest,
    fact source "Die familiengerichtliche Entscheidung ist rechtskräftig" f.familyCourtFinal,
    fact source "Der bisher zugeordnete Mann ist nach der Entscheidung nicht der leibliche Vater"
      f.notBiologicalFather]

structure FormerMarriageFacts where
  dissolvedByDeathBeforeBirth : Evidence := .unknown
  daysAfterDeath : MeasuredDays := .unknown
  longerConception : LongerConception := .unknown
  newHusbandAtBirth : Evidence := .unknown
  successfulContestOfNewHusband : ContestFacts := {}
  deriving Repr

def withinDeathWindow (f : FormerMarriageFacts) : Guard :=
  match f.daysAfterDeath with
  | .unknown => fact deathFatherId "Zeit zwischen Eheauflösung und Geburt ist festgestellt" .unknown
  | .disputed => fact deathFatherId "Zeit zwischen Eheauflösung und Geburt ist festgestellt" .disputed
  | .known elapsed =>
    if elapsed ≤ 300 then .check s!"Geburt innerhalb von 300 Tagen ({elapsed})" true else
    match f.longerConception with
    | .noneEstablished => .check s!"300-Tage-Grenze ohne feststehenden längeren Zeitraum eingehalten ({elapsed})" false
    | .established days => .check s!"Feststehender Zeitraum zwischen Empfängnis und Geburt ausreichend ({elapsed} ≤ {days})"
        (elapsed ≤ days)
    | .unknown => fact longerPeriodId "Ein die 300-Tage-Grenze verlängernder Zeitraum ist festgestellt" .unknown
    | .disputed => fact longerPeriodId "Ein die 300-Tage-Grenze verlängernder Zeitraum ist festgestellt" .disputed

def formerCandidate (f : FormerMarriageFacts) : Guard :=
  .all [fact deathFatherId "Die bezeichnete Ehe wurde vor der Geburt durch Tod aufgelöst"
      f.dissolvedByDeathBeforeBirth, withinDeathWindow f]

def laterHusbandPriority (f : FormerMarriageFacts) : Guard :=
  .all [formerCandidate f, fact newHusbandId "Der neue Ehemann ist nach der Ehe bei Geburt Kandidat"
      f.newHusbandAtBirth,
    .deny (finalContestFinding f.successfulContestOfNewHusband formerAfterContestId)]

def formerAfterContest (f : FormerMarriageFacts) : Guard :=
  .all [formerCandidate f, fact formerAfterContestId "Der neue Ehemann war der konkurrierende Vater"
      f.newHusbandAtBirth,
    finalContestFinding f.successfulContestOfNewHusband formerAfterContestId]

def formerFather (f : FormerMarriageFacts) : Guard :=
  .any [.all [formerCandidate f, .deny (fact newHusbandId "Der neue Ehemann war bei Geburt mit der Mutter verheiratet"
      f.newHusbandAtBirth)], formerAfterContest f]

inductive ParentageOrigin where
  | marriage | acknowledgment | formerMarriageDeath | judicial | none | unknown | disputed
  deriving BEq, DecidableEq, Repr

def eligibleNonJudicialOrigin (origin : ParentageOrigin) (source label : String) : Guard :=
  let e := match origin with
    | .marriage | .acknowledgment | .formerMarriageDeath => .yes
    | .judicial | .none => .no
    | .unknown => .unknown
    | .disputed => .disputed
  fact source label e

inductive Capacity where
  | capable | limited | incapable | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive Actor where
  | person | legalRepresentative | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

def actorIs (source label : String) (actual expected : Actor) : Guard :=
  fact source label (match actual with
    | .unknown => .unknown
    | .disputed => .disputed
    | _ => if actual == expected then .yes else .no)

structure Declaration where
  made : Event := {}
  actor : Actor := .unknown
  capacity : Capacity := .unknown
  conditional : Evidence := .unknown
  fixedTerm : Evidence := .unknown
  publicRecording : Evidence := .unknown
  reservationRequirementsMet : Evidence := .unknown
  representativeAuthorized : Evidence := .unknown
  representativeIsBetreuer : Evidence := .unknown
  familyApproval : Evidence := .unknown
  careCourtApproval : Evidence := .unknown
  deriving Repr

private def noDeclaration : Declaration := { made := noEvent }

def unconditional (d : Declaration) (source : String) : Guard :=
  .all [.deny (fact source "Erklärung ist unter einer Bedingung abgegeben" d.conditional),
    .deny (fact source "Erklärung enthält eine Zeitbestimmung" d.fixedTerm)]

def capacityIs (source label : String) (observed : Capacity) (valid : List Capacity) : Guard :=
  fact source label (match observed with
    | .unknown => .unknown
    | .disputed => .disputed
    | _ => if valid.contains observed then .yes else .no)

def compliantPersonal (d : Declaration) : Guard :=
  .all [actorIs personallyId "Die Person erklärt selbst" d.actor .person,
    capacityIs personallyId "Persönliche Erklärung bei Geschäftsfähigkeit oder beschränkter Geschäftsfähigkeit"
      d.capacity [.capable, .limited],
    fact reservationId "Eine etwa anwendbare Anordnung nach § 1825 ist beachtet" d.reservationRequirementsMet]

def familyCourtApproval (d : Declaration) : Guard :=
  .all [.deny (fact familyForIncapableId "Gesetzlicher Vertreter ist ein Betreuer" d.representativeIsBetreuer),
    fact familyForIncapableId "Die erforderliche familiengerichtliche Genehmigung liegt vor" d.familyApproval]

def careCourtApproval (d : Declaration) : Guard :=
  .all [fact careForIncapableId "Gesetzlicher Vertreter ist ein Betreuer" d.representativeIsBetreuer,
    fact careForIncapableId "Die erforderliche betreuungsgerichtliche Genehmigung liegt vor" d.careCourtApproval]

def adultDeclarationMode (d : Declaration) : Guard :=
  .any [compliantPersonal d, .all [
    capacityIs familyForIncapableId "Die vertretene Person ist geschäftsunfähig" d.capacity [.incapable],
    actorIs familyForIncapableId "Der gesetzliche Vertreter gibt die Erklärung ab" d.actor .legalRepresentative,
    fact familyForIncapableId "Der Vertreter ist zu genau dieser Erklärung befugt" d.representativeAuthorized,
    .any [familyCourtApproval d, careCourtApproval d]]]

def adultConsent (d : Declaration) (source : String) (t : Tick) : Guard :=
  .all [d.made.byCutoff source "Erforderliche Zustimmung abgegeben" t,
    unconditional d source, adultDeclarationMode d,
    fact recordingId "Zustimmung ist öffentlich beurkundet" d.publicRecording]

structure ChildConsentFacts where
  declaration : Declaration := {}
  ageYears : Option Nat := none
  statutoryApprovalOfSelfConsent : Declaration := {}
  motherHasCustodyInThisRespect : Evidence := .unknown
  deriving Repr

def childCompetenceAge (f : ChildConsentFacts) (older : Bool) : Guard :=
  let source := if older then childFrom14Id else childUnder14Id
  match f.ageYears with
  | none => fact source "Vollendete Lebensjahre des beschränkt geschäftsfähigen Kindes festgestellt" .unknown
  | some age => .check s!"Vollendung des 14. Lebensjahres im bezeichneten Zweig ({age})"
      (if older then 14 ≤ age else age < 14)

def childConsentFiction (f : ChildConsentFacts) (motherActuallyConsented : Guard) : Guard :=
  .all [fact motherCustodyFictionId "Die elterliche Sorge der Mutter umfasst diese Zustimmung"
    f.motherHasCustodyInThisRespect, motherActuallyConsented]

def childConsent (f : ChildConsentFacts) (motherActuallyConsented : Guard) (t : Tick) : Guard :=
  let d := f.declaration
  let basic := .all [d.made.byCutoff childConsentId "Kindzustimmung abgegeben" t,
    unconditional d consentTimingId, fact recordingId "Kindzustimmung öffentlich beurkundet" d.publicRecording]
  let virtualConsent := childConsentFiction f motherActuallyConsented
  let representativeDeclaration := .all [basic,
    actorIs childNoCourtId "Gesetzlicher Vertreter erklärt für das Kind" d.actor .legalRepresentative,
    fact childNoCourtId "Vertretungsbefugnis für die Kindzustimmung besteht" d.representativeAuthorized]
  let a := f.statutoryApprovalOfSelfConsent
  let representativeApproval := .all [a.made.byCutoff childFrom14Id "Gesetzlicher Vertreter stimmt der Kindzustimmung zu" t,
    actorIs childFrom14Id "Gesetzlicher Vertreter gibt die Zustimmung zur Kindzustimmung ab" a.actor .legalRepresentative,
    fact childFrom14Id "Vertretungsbefugnis für die Zustimmung zur Kindzustimmung besteht" a.representativeAuthorized,
    unconditional a consentTimingId, fact recordingId "Zustimmung zur Kindzustimmung öffentlich beurkundet" a.publicRecording]
  let throughRepresentative := .all [.any [
      capacityIs childNoCourtId "Kind ist geschäftsunfähig" d.capacity [.incapable],
      .all [capacityIs childUnder14Id "Kind ist beschränkt geschäftsfähig" d.capacity [.limited],
        childCompetenceAge f false]], .any [representativeDeclaration, virtualConsent]]
  let byOlderMinor := .all [capacityIs childFrom14Id "Kind ist beschränkt geschäftsfähig" d.capacity [.limited],
    childCompetenceAge f true, basic, compliantPersonal d, .any [representativeApproval, virtualConsent]]
  let byCapableChild := .all [capacityIs childNoCourtId "Kind ist geschäftsfähig" d.capacity [.capable],
    basic, compliantPersonal d]
  .any [throughRepresentative, byOlderMinor, byCapableChild]

structure ForeignConsentFacts where
  requiredUnder85a : Evidence := .unknown
  issuedAndLegallyRelevant : Evidence := .unknown
  fictionUnder85c : Event := {}
  deriving Repr

def requiredForeignConsentMet (f : ForeignConsentFacts) (t : Tick) : Guard :=
  .any [.deny (fact agencyConsentId "Zustimmung der Ausländerbehörde nach § 85a ist erforderlich"
      f.requiredUnder85a),
    fact agencyConsentId "Behördliche Zustimmung ist wirksam erteilt" f.issuedAndLegallyRelevant,
    f.fictionUnder85c.byCutoff agencyConsentId "Zustimmung gilt nach § 85c Absatz 3 als erteilt" t]

structure HealingFacts where
  domesticEntry : Event := {}
  consularRecognition : Event := {}
  consularMotherConsent : Event := {}
  noEntryAtConsularRecord : Evidence := .unknown
  erroneousApprovalNote : Evidence := .unknown
  noInstructionByImmigrationAuthority : Evidence := .unknown
  adjustmentFromDomesticEntryVerified : Evidence := .unknown
  firstMomentAfterDomesticPeriod : Option Tick := none
  adjustmentFromConsularRecordVerified : Evidence := .unknown
  firstMomentAfterConsularPeriod : Option Tick := none
  approvalWithdrawn : Event := {}
  registerNowIncorrectBecauseOfWithdrawal : Evidence := .unknown
  correspondingConsularTollingTrigger : Evidence := .unknown
  suspensionOrderedAndActive : Evidence := .unknown
  deriving Repr

def withdrawalTollingFacts (f : HealingFacts) (t : Tick) : Guard :=
  .all [f.approvalWithdrawn.byCutoff withdrawalTollingId "Zustimmung nach § 85d zurückgenommen" t,
    .any [fact withdrawalTollingId "Eintragung dadurch unrichtig" f.registerNowIncorrectBecauseOfWithdrawal,
      fact consularTollingId "Die Voraussetzungen der entsprechenden Hemmung im Konsularfall liegen vor"
        f.correspondingConsularTollingTrigger]]

def tolling (f : HealingFacts) (t : Tick) : Guard :=
  .all [withdrawalTollingFacts f t,
    .deny (fact suspensiveId "Aufschiebende Wirkung gegen die Rücknahme ist angeordnet und gilt noch"
      f.suspensionOrderedAndActive)]

def tollingSuspended (f : HealingFacts) (t : Tick) : Guard :=
  .all [withdrawalTollingFacts f t,
    fact suspensiveId "Aufschiebende Wirkung gegen die Rücknahme ist angeordnet und gilt noch"
      f.suspensionOrderedAndActive]

def consularStart (f : HealingFacts) (immigration : ForeignConsentFacts) (t : Tick) : Guard :=
  .all [fact consularStartId "Bei konsularischer Beurkundung lag noch kein deutscher Registereintrag vor"
      f.noEntryAtConsularRecord,
    fact consularStartId "Die Zustimmung der Ausländerbehörde ist erforderlich" immigration.requiredUnder85a,
    .any [f.consularRecognition.byCutoff consularStartId "Anerkennung in deutscher Auslandsvertretung beurkundet" t,
      f.consularMotherConsent.byCutoff consularStartId "Mutterzustimmung in deutscher Auslandsvertretung beurkundet" t],
    .any [fact erroneousNoteId "Urkunde vermerkt die behördliche Zustimmung fehlerhaft" f.erroneousApprovalNote,
      fact noInstructionId "Ausländerbehörde belehrte Beteiligte nicht über das Zustimmungserfordernis"
        f.noInstructionByImmigrationAuthority]]

private def verifiedFiveYearEnd (anchors : List Event) (verified : Evidence) (ended : Option Tick) (t : Tick) : Guard :=
  .all [fact fiveYearCureId "Fünfjahreszeitraum ab dieser Grundlage unter Berücksichtigung aller Hemmungen festgestellt"
      verified,
    match ended with
    | some e => .all [.check s!"Fünfjahreszeitraum verstrichen ({e} ≤ {t})" (e ≤ t),
      .any (anchors.map (fun entry => preceded fiveYearCureId "Fristbeginn liegt vor dem Fristablauf"
        entry (.known e)))]
    | none => fact fiveYearCureId "Ablaufzeitpunkt festgestellt" .unknown]

def healedByDelay (f : HealingFacts) (immigration : ForeignConsentFacts) (t : Tick) : Guard :=
  .any [.all [f.domesticEntry.byCutoff fiveYearCureId "Eintragung in ein deutsches Personenstandsregister" t,
      verifiedFiveYearEnd [f.domesticEntry] f.adjustmentFromDomesticEntryVerified f.firstMomentAfterDomesticPeriod t],
    .all [consularStart f immigration t,
      verifiedFiveYearEnd [f.consularRecognition, f.consularMotherConsent]
        f.adjustmentFromConsularRecordVerified f.firstMomentAfterConsularPeriod t]]

structure RecognitionFacts where
  acknowledgment : Declaration := {}
  birth : Event := {}
  existingOtherFather : Evidence := .unknown
  otherFatherOrigin : ParentageOrigin := .unknown
  biologicalAcknowledger : Evidence := .unknown
  otherFatherDeceased : Evidence := .unknown
  consentOtherFather : Declaration := {}
  motherDeceased : Evidence := .unknown
  consentMother : Declaration := {}
  consentChild : ChildConsentFacts := {}
  otherPaternityProcedure : Event := {}
  otherPaternityProcedurePending : Evidence := .unknown
  qualifiedCourtRecord : Evidence := .unknown
  differentStatutoryClaimEffect : Evidence := .unknown
  immigration : ForeignConsentFacts := {}
  healing : HealingFacts := {}
  deriving Repr

def otherFatherApproval (f : RecognitionFacts) (t : Tick) : Guard :=
  .any [adultConsent f.consentOtherFather otherFatherTimingId t,
    fact otherFatherDeceasedId "Anderer bisheriger Vater ist verstorben" f.otherFatherDeceased]

def lawfulReplacement (f : RecognitionFacts) (t : Tick) : Guard :=
  .all [fact alternativeFatherId "Ein anderer Mann ist bereits rechtlicher Vater" f.existingOtherFather,
    fact alternativeFatherId "Der Anerkennende ist der leibliche Vater" f.biologicalAcknowledger,
    eligibleNonJudicialOrigin f.otherFatherOrigin replaceOriginId
      "Bisherige Vaterschaft folgt aus § 1592 Nummer 1 oder 2 oder aus § 1593",
    otherFatherApproval f t]

def competingProcedureBlock (f : RecognitionFacts) : Guard :=
  .all [preceded competingProcedureId "Verfahren zur Feststellung der Vaterschaft eines anderen Mannes vor Anerkennung eingeleitet"
      f.otherPaternityProcedure f.acknowledgment.made,
    fact competingProcedureId "Dieses Verfahren ist noch anhängig" f.otherPaternityProcedurePending,
    .deny (fact recordedExceptionId "Anerkennung zur Niederschrift nach § 180 Absatz 2 FamFG"
      f.qualifiedCourtRecord)]

def recordedPendingException (f : RecognitionFacts) : Guard :=
  .all [preceded competingProcedureId "Verfahren zur Feststellung der Vaterschaft eines anderen Mannes vor Anerkennung eingeleitet"
      f.otherPaternityProcedure f.acknowledgment.made,
    fact competingProcedureId "Dieses Verfahren ist noch anhängig" f.otherPaternityProcedurePending,
    fact recordedExceptionId "Anerkennung zur Niederschrift nach § 180 Absatz 2 FamFG" f.qualifiedCourtRecord]

def motherActuallyConsented (f : RecognitionFacts) (t : Tick) : Guard :=
  adultConsent f.consentMother consentTimingId t

def motherConsentSatisfied (f : RecognitionFacts) (t : Tick) : Guard :=
  .any [motherActuallyConsented f t, fact deceasedMotherId "Mutter ist verstorben" f.motherDeceased]

def civilRequirements (f : RecognitionFacts) (t : Tick) : Guard :=
  .all [unconditional f.acknowledgment conditionalId,
    .any [.deny (fact existingFatherId "Die Vaterschaft eines anderen Mannes besteht" f.existingOtherFather),
      lawfulReplacement f t],
    .deny (competingProcedureBlock f), adultDeclarationMode f.acknowledgment,
    fact recordingId "Anerkennung öffentlich beurkundet" f.acknowledgment.publicRecording,
    motherConsentSatisfied f t, childConsent f.consentChild (motherActuallyConsented f t) t]

def recognitionRequirements (f : RecognitionFacts) (t : Tick) : Guard :=
  .all [civilRequirements f t, requiredForeignConsentMet f.immigration t]

def recognitionMade (f : RecognitionFacts) (t : Tick) : Guard :=
  f.acknowledgment.made.byCutoff claimFromEffectiveId "Erklärung der Anerkennung abgegeben" t

def effectiveRecognition (f : RecognitionFacts) (t : Tick) : Guard :=
  .all [recognitionMade f t, f.birth.byCutoff prenatalId "Das Kind ist geboren" t,
    .any [recognitionRequirements f t, healedByDelay f.healing f.immigration t]]

def ineffectiveRecognition (f : RecognitionFacts) (t : Tick) : Guard :=
  .all [recognitionMade f t, .deny (recognitionRequirements f t),
    .deny (healedByDelay f.healing f.immigration t)]

def replacementFromBirth (f : RecognitionFacts) (t : Tick) : Guard :=
  .all [recognitionMade f t, recognitionRequirements f t, lawfulReplacement f t,
    f.birth.byCutoff replacementAtBirthId "Kind geboren" t]

def assertionOfEffects (f : RecognitionFacts) (t : Tick) : Guard :=
  .all [effectiveRecognition f t,
    .deny (fact claimFromEffectiveId "Eine Sondervorschrift bestimmt einen anderen Geltendmachungszeitpunkt"
      f.differentStatutoryClaimEffect)]

structure CustodialInterimFacts where
  within85aOne : Evidence := .unknown
  validMaternalCustodyDeclaration : Evidence := .unknown
  validAcknowledgerCustodyDeclaration : Evidence := .unknown
  maternalDeath : Event := {}
  maternalCustodySuspendedUnder1673One : Evidence := .unknown
  finalAgencyDecision : Event := {}
  agencyDecisionFiction : Event := {}
  guardianAppointed : Event := {}
  deriving Repr

def interimRepresentationEnded (f : CustodialInterimFacts) (t : Tick) : Guard :=
  .any [f.finalAgencyDecision.byCutoff custodialEndDecisionId "Bestandskräftige Entscheidung nach § 85c Absatz 1 Satz 1" t,
    f.agencyDecisionFiction.byCutoff custodialEndFictionId "Fiktionswirkung des § 85c Absatz 3 eingetreten" t,
    f.guardianAppointed.byCutoff custodialEndGuardianId "Familiengericht hat nach § 1773 Absatz 1 oder § 1781 Absatz 1 einen Vormund bestellt" t]

def interimProtectionBasis (f : CustodialInterimFacts) (t : Tick) : Guard :=
  .all [fact custodialAuthorityId "Fallgruppe des § 85a Absatz 1 liegt vor" f.within85aOne,
    fact custodialAuthorityId "Wirksame Sorgeerklärung der Mutter nach § 1626a Absatz 1" f.validMaternalCustodyDeclaration,
    fact custodialAuthorityId "Wirksame Sorgeerklärung des Anerkennenden nach § 1626a Absatz 1"
      f.validAcknowledgerCustodyDeclaration,
    .any [f.maternalDeath.byCutoff custodialAuthorityId "Mutter verstorben" t,
      fact custodialAuthorityId "Elterliche Sorge der Mutter ruht nach § 1673 Absatz 1"
        f.maternalCustodySuspendedUnder1673One]]

def interimRepresentation (f : CustodialInterimFacts) (t : Tick) : Guard :=
  .all [interimProtectionBasis f t, .deny (interimRepresentationEnded f t)]

inductive FamilyRole where
  | father | mother | child | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure ClarificationFacts where
  claimant : FamilyRole := .unknown
  respondent : FamilyRole := .unknown
  familyRolesEstablished : Evidence := .unknown
  purposeBiologicalParentage : Evidence := .unknown
  competentApplicationMade : Evidence := .unknown
  clarificationProceedingPending : Evidence := .unknown
  consentGiven : Evidence := .unknown
  childMinor : Evidence := .unknown
  seriousWelfareImpairment : Evidence := .unknown
  unreasonableAfterBalancing : Evidence := .unknown
  claimantConsented : Evidence := .unknown
  claimantProvidedSample : Evidence := .unknown
  eligiblePersonCommissionedInvestigation : Evidence := .unknown
  disputeAboutReportAccess : Evidence := .unknown
  deriving Repr

def clarificationPair (claimant respondent : FamilyRole) : Evidence :=
  match claimant, respondent with
  | .father, .mother | .father, .child | .mother, .father | .mother, .child |
    .child, .father | .child, .mother => .yes
  | .disputed, _ | _, .disputed => .disputed
  | .unknown, _ | _, .unknown => .unknown
  | _, _ => .no

def clarificationClaim (f : ClarificationFacts) : Guard :=
  let source := match f.claimant with
    | .father => clarificationFatherId
    | .mother => clarificationMotherId
    | .child => clarificationChildId
    | _ => clarificationId
  .all [fact source "Beteiligte bilden die gesetzlich bezeichnete Rollenbeziehung"
    (clarificationPair f.claimant f.respondent),
    fact clarificationId "Familienrollen rechtlich festgestellt" f.familyRolesEstablished,
    fact clarificationId "Anliegen ist die Klärung der leiblichen Abstammung des Kindes"
      f.purposeBiologicalParentage]

def welfareStay (f : ClarificationFacts) : Guard :=
  .all [fact childWelfareStayId "Ein gerichtliches Klärungsverfahren ist anhängig" f.clarificationProceedingPending,
    fact childWelfareStayId "Kind ist minderjährig" f.childMinor,
    fact childWelfareStayId "Die Klärung würde das Kindeswohl erheblich beeinträchtigen" f.seriousWelfareImpairment,
    fact childWelfareStayId "Beeinträchtigung wäre nach Berücksichtigung der Belange des Klärungsberechtigten unzumutbar"
      f.unreasonableAfterBalancing]

def courtReplacement (f : ClarificationFacts) : Guard :=
  .all [clarificationClaim f,
    fact courtReplacementId "Ein Klärungsberechtigter hat den entsprechenden Antrag gestellt" f.competentApplicationMade,
    .deny (fact courtReplacementId "Die begehrte Einwilligung wurde erteilt" f.consentGiven),
    .deny (welfareStay f)]

def reportAccess (f : ClarificationFacts) : Guard :=
  .all [fact reportAccessId "Die Einsicht begehrende Person hat eingewilligt" f.claimantConsented,
    fact reportAccessId "Die Einsicht begehrende Person hat eine Probe abgegeben" f.claimantProvidedSample,
    fact reportAccessId "Der angegangene Klärungsberechtigte hat die Untersuchung durchführen lassen"
      f.eligiblePersonCommissionedInvestigation]

structure ParentageFacts where
  birth : Event := {}
  womanGaveBirth : Evidence := .unknown
  candidateMarriedToMotherAtBirth : Evidence := .unknown
  judicialFinding1600d : Evidence := .unknown
  judicialFinding182OneFamFG : Evidence := .unknown
  recordedFatherOrigin : ParentageOrigin := .unknown
  contest : ContestFacts := {}
  deriving Repr

def maternity (f : ParentageFacts) (t : Tick) : Guard :=
  .all [f.birth.byCutoff maternityId "Das Kind ist geboren" t,
    fact maternityId "Die bezeichnete Frau hat dieses Kind geboren" f.womanGaveBirth]

def maritalPaternityGround (f : ParentageFacts) (t : Tick) : Guard :=
  .all [f.birth.byCutoff marriageFatherId "Das Kind ist geboren" t,
    fact marriageFatherId "Der bezeichnete Mann war bei Geburt mit der Mutter verheiratet"
      f.candidateMarriedToMotherAtBirth]

def judicialPaternity (f : ParentageFacts) (t : Tick) : Guard :=
  .all [f.birth.byCutoff judicialFatherId "Das Kind ist geboren" t,
    .any [fact judicialFatherId "Vaterschaft ist nach § 1600d gerichtlich festgestellt" f.judicialFinding1600d,
      fact judicialFatherId "Vaterschaft ist nach § 182 Absatz 1 FamFG gerichtlich festgestellt"
        f.judicialFinding182OneFamFG]]

def acknowledgmentPaternity (f : RecognitionFacts) (t : Tick) : Guard :=
  .all [f.birth.byCutoff acknowledgmentFatherId "Das Kind ist geboren" t, effectiveRecognition f t]

def paternityContestedEffect (f : ParentageFacts) (t : Tick) : Guard :=
  .all [f.birth.byCutoff paternityContestId "Das Kind ist geboren" t,
    eligibleNonJudicialOrigin f.recordedFatherOrigin paternityContestId
      "Die bisherige Zuordnung stützt sich auf § 1592 Nummer 1 oder 2 oder § 1593",
    finalContestFinding f.contest paternityContestId]

private def beforeBirth (d : Declaration) (birth : Event) (source : String) (t : Tick) : Guard :=
  .all [d.made.byCutoff source "Erklärung ist abgegeben" t,
    .any [preceded source "Erklärung erfolgte vor Geburt" d.made birth,
      .deny (birth.byCutoff source "Das Kind ist zum Bezugszeitpunkt schon geboren" t)]]

private def branching (subject id : String) (sources : List String) (outcome : String) (guard : Guard)
    (eventAt : Option Tick := none) : Branch String := { id, sources, subject, outcome, guard, eventAt }

def kinshipBranches (subject : String) (f : KinshipFacts) : List (Branch String) :=
  [branching subject "k-straight" [straightId] "Verwandtschaft in gerader Linie" (lineal f),
    branching subject "k-collateral" [collateralId] "Verwandtschaft in der Seitenlinie" (collateral f),
    branching subject "k-straight-degree" [degreeId, straightId]
      s!"Gerade Linie im Grad {linealDegree f}" (.all [lineal f, relevantDegreePath f]),
    branching subject "k-collateral-degree" [degreeId, collateralId]
      s!"Seitenlinie im Grad {collateralDegree f}" (.all [collateral f, relevantDegreePath f])]

def affinityBranches (subject : String) (f : AffinityFacts) : List (Branch String) :=
  [branching subject "k-affinity" [affinityId] "Schwägerschaft" (affinity f),
    branching subject "k-affinity-straight-degree" [affinityId, affinityDegreeId, degreeId, straightId]
      s!"Schwägerschaft in der geraden Linie im Grad {linealDegree f.kinship}"
      (.all [affinityBase f, lineal f.kinship, relevantDegreePath f.kinship]),
    branching subject "k-affinity-collateral-degree" [affinityId, affinityDegreeId, degreeId, collateralId]
      s!"Schwägerschaft in der Seitenlinie im Grad {collateralDegree f.kinship}"
      (.all [affinityBase f, collateral f.kinship, relevantDegreePath f.kinship]),
    branching subject "k-affinity-persists" [affinityAfterMarriageId, affinityId]
      "Schwägerschaft besteht nach Auflösung der Ehe fort" (affinityPersists f)]

def parentageBranches (subject : String) (f : ParentageFacts) (t : Tick) : List (Branch String) :=
  [branching subject "k-birth-mother" [maternityId] "Gebärende Frau ist Mutter des Kindes"
      (maternity f t) f.birth.time,
    branching subject "k-marital-father" [marriageFatherId] "Ehe bei Geburt begründet die ursprüngliche Vaterschaft"
      (maritalPaternityGround f t) f.birth.time,
    branching subject "k-judicial-father" [judicialFatherId] "Vaterschaft ist auf gesetzlich bezeichnetem Weg gerichtlich festgestellt"
      (judicialPaternity f t),
    branching subject "k-paternity-contest" [paternityContestId]
      "Die bezeichnete Vaterschaft entfällt rückwirkend ab Geburt"
      (paternityContestedEffect f t) f.birth.time,
    branching subject "k-maternity-stable" [maternityStableId, maternityId]
      "Die Mutterschaft der Gebärenden ist unanfechtbar" (maternity f t)]

def formerBranches (subject : String) (f : FormerMarriageFacts) : List (Branch String) :=
  let extended := match f.longerConception with
    | .established days => .check s!"Feststehender Zeitraum {days} Tage übersteigt 300 Tage" (300 < days)
    | .noneEstablished => .bottom
    | .unknown => fact longerPeriodId "Ein längerer Zeitraum steht fest" .unknown
    | .disputed => fact longerPeriodId "Ein längerer Zeitraum steht fest" .disputed
  [branching subject "k-former-candidate" [deathFatherId, longerPeriodId, marriageFatherId]
      "Vaterschaftszuordnung aus der durch Tod aufgelösten Ehe kommt zum Zuge" (formerCandidate f),
    branching subject "k-former-extended-period" [longerPeriodId, deathFatherId]
      "Der feststehende längere Empfängniszeitraum ist maßgeblich"
      (.all [fact deathFatherId "Ehe wurde durch Tod aufgelöst" f.dissolvedByDeathBeforeBirth, extended]),
    branching subject "k-former-father" [deathFatherId, longerPeriodId, formerAfterContestId]
      "Vaterschaft des früheren Ehemanns" (formerFather f),
    branching subject "k-new-husband-priority" [newHusbandId, marriageFatherId, deathFatherId]
      "Bei doppelter Zuordnung ist ausschließlich der neue Ehemann Vater" (laterHusbandPriority f),
    branching subject "k-former-after-contest" [formerAfterContestId, newHusbandId, paternityContestId]
      "Nach erfolgreicher Anfechtung der Vaterschaft des neuen Ehemanns wird das Kind dem früheren Ehemann zugeordnet"
      (formerAfterContest f)]

private def acknowledgmentSources : List String := [existingFatherId, conditionalId, competingProcedureId,
  recordedExceptionId, motherConsentId, deceasedMotherId, childConsentId, consentTimingId,
  alternativeFatherId, replaceOriginId, otherFatherConsentId, otherFatherTimingId, otherFatherDeceasedId,
  personallyId, reservationId, familyForIncapableId, careForIncapableId, parentApplicationId,
  childNoCourtId, childUnder14Id, childFrom14Id, motherCustodyFictionId, recordingId, agencyConsentId]

def recognitionBranches (subject : String) (f : RecognitionFacts) (t : Tick) : List (Branch String) :=
  let decl := recognitionMade f t
  let child := f.consentChild
  let childOk := childConsent child (motherActuallyConsented f t) t
  let activeReplacement := replacementFromBirth f t
  [branching subject "k-ack-effective" (defectId :: fiveYearCureId :: acknowledgmentSources)
      "Anerkennung ist zum Bezugszeitpunkt wirksam" (effectiveRecognition f t),
    branching subject "k-ack-ineffective" (defectId :: fiveYearCureId :: acknowledgmentSources)
      "Anerkennung ist wegen eines bezeichneten Erfordernismangels derzeit unwirksam" (ineffectiveRecognition f t),
    branching subject "k-ack-assertable" [claimFromEffectiveId, defectId, fiveYearCureId]
      "Wirkungen der wirksamen Anerkennung können zu diesem Zeitpunkt geltend gemacht werden"
      (assertionOfEffects f t) t,
    branching subject "k-ack-father" [acknowledgmentFatherId, defectId, fiveYearCureId]
      "Der Anerkennende ist nach wirksamer Anerkennung rechtlicher Vater" (acknowledgmentPaternity f t),
    branching subject "k-ack-prenatal" [prenatalId] "Die Abgabe der Anerkennung vor Geburt ist zulässig"
      (beforeBirth f.acknowledgment f.birth prenatalId t),
    branching subject "k-ack-existing-father-block" [existingFatherId, alternativeFatherId, fiveYearCureId]
      "Bestehende andere Vaterschaft sperrt die vorliegende Anerkennung"
      (.all [decl, fact existingFatherId "Andere Vaterschaft besteht" f.existingOtherFather,
        .deny (lawfulReplacement f t), .deny (healedByDelay f.healing f.immigration t)]),
    branching subject "k-ack-procedure-block" [competingProcedureId, recordedExceptionId, fiveYearCureId]
      "Das zuvor eingeleitete konkurrierende Verfahren sperrt die vorliegende Anerkennung"
      (.all [decl, competingProcedureBlock f, .deny (healedByDelay f.healing f.immigration t)]),
    branching subject "k-ack-court-exception" [recordedExceptionId, competingProcedureId]
      "Die gesetzlich bezeichnete Gerichtsniederschrift greift als Ausnahme der Verfahrenssperre"
      (recordedPendingException f),
    branching subject "k-ack-conditional" [conditionalId, fiveYearCureId]
      "Bedingung oder Zeitbestimmung stellt einen Unwirksamkeitsgrund dar"
      (.all [decl, .deny (unconditional f.acknowledgment conditionalId),
        .deny (healedByDelay f.healing f.immigration t)]),
    branching subject "k-ack-mother-consented" [motherConsentId, consentTimingId, parentApplicationId, recordingId]
      "Die nach § 1595 erforderliche Mutterzustimmung ist abgegeben" (motherActuallyConsented f t),
    branching subject "k-ack-deceased-mother" [deceasedMotherId]
      "Zustimmung der verstorbenen Mutter ist entbehrlich"
      (.all [decl, fact deceasedMotherId "Mutter verstorben" f.motherDeceased]),
    branching subject "k-ack-prenatal-consent" [consentTimingId, prenatalId, motherConsentId]
      "Die Mutter hat die zulässige vorgeburtliche Zustimmung abgegeben"
      (.all [motherActuallyConsented f t, beforeBirth f.consentMother f.birth consentTimingId t]),
    branching subject "k-ack-child-consent" [childConsentId, childNoCourtId, childUnder14Id, childFrom14Id,
        motherCustodyFictionId, consentTimingId, recordingId]
      "Die erforderliche Kindzustimmung ist nach dem maßgeblichen Status abgegeben" childOk,
    branching subject "k-ack-child-consent-fiction" [motherCustodyFictionId, childConsentId]
      "Voraussetzungen der Fiktion der Vertretererklärung oder Vertreterzustimmung liegen vor"
      (.all [childConsentFiction child (motherActuallyConsented f t),
        capacityIs motherCustodyFictionId "Kind benötigt eine Vertretererklärung oder -zustimmung"
          child.declaration.capacity [.limited, .incapable]]),
    branching subject "k-ack-displace-father" [alternativeFatherId, replaceOriginId, otherFatherConsentId,
        otherFatherDeceasedId, otherFatherTimingId, parentApplicationId, replacementAtBirthId]
      "Die wirksame Anerkennung des leiblichen Vaters ersetzt die bisherige Vaterschaft rückwirkend ab Geburt"
      activeReplacement f.birth.time,
    branching subject "k-ack-deceased-other-father" [otherFatherDeceasedId, alternativeFatherId, replaceOriginId]
      "Zustimmung des verstorbenen bisherigen Vaters ist für diese Ersetzung entbehrlich"
      (.all [decl, lawfulReplacement f t, fact otherFatherDeceasedId "Anderer bisheriger Vater verstorben"
        f.otherFatherDeceased]),
    branching subject "k-ack-personal" [personallyId, reservationId]
      "Der Mann hat die Anerkennung persönlich unter Beachtung eines etwaigen Einwilligungsvorbehalts abgegeben"
      (.all [decl, compliantPersonal f.acknowledgment]),
    branching subject "k-ack-represented" [familyForIncapableId, careForIncapableId]
      "Die Anerkennung des Geschäftsunfähigen erfolgt durch befugten gesetzlich vertretenen Weg mit einschlägiger Genehmigung"
      (.all [decl, capacityIs familyForIncapableId "Anerkennender ist geschäftsunfähig"
        f.acknowledgment.capacity [.incapable], adultDeclarationMode f.acknowledgment]),
    branching subject "k-ack-public-recording" [recordingId]
      "Die abgegebene Anerkennung ist öffentlich beurkundet"
      (.all [decl, fact recordingId "Öffentliche Beurkundung festgestellt" f.acknowledgment.publicRecording]),
    branching subject "k-ack-dispatch" [dispatchId, recordingId]
      "Beglaubigte Abschriften sind Vater, Mutter und Kind sowie dem Standesamt zu übersenden"
      (.all [decl, fact recordingId "Anerkennung ist öffentlich beurkundet" f.acknowledgment.publicRecording]),
    branching subject "k-ack-authority-block" [agencyConsentId, fiveYearCureId]
      "Die erforderliche behördliche Zustimmung fehlt und sperrt die vorliegende Anerkennung"
      (.all [decl, .deny (requiredForeignConsentMet f.immigration t),
        .deny (healedByDelay f.healing f.immigration t)]),
    branching subject "k-ack-healed" [fiveYearCureId, consularStartId]
      "Der maßgebliche Fünfjahreszeitraum ist verstrichen und heilt die Anerkennung"
      (.all [decl, healedByDelay f.healing f.immigration t]),
    branching subject "k-period-tolling" [withdrawalTollingId, consularTollingId]
      "Die Rücknahme der Zustimmung hemmt den Fünfjahreszeitraum"
      (tolling f.healing t),
    branching subject "k-period-suspensive" [suspensiveId, withdrawalTollingId, consularTollingId]
      "Angeordnete aufschiebende Wirkung nimmt der Rücknahme aktuell ihre Hemmungsfolge"
      (tollingSuspended f.healing t),
    branching subject "k-period-consular" [consularStartId, erroneousNoteId, noInstructionId]
      "Die Beurkundung in der deutschen Auslandsvertretung setzt hier die Frist in Lauf"
      (consularStart f.healing f.immigration t)]

def interimBranches (subject : String) (f : CustodialInterimFacts) (t : Tick) : List (Branch String) :=
  [branching subject "k-interim-power" [custodialAuthorityId, custodialEndDecisionId,
      custodialEndFictionId, custodialEndGuardianId]
      "Interimsvertretungsrecht des Anerkennenden für alle persönlichen und vermögensrechtlichen Angelegenheiten des Kindes"
      (interimRepresentation f t),
    branching subject "k-interim-power-ended" [custodialAuthorityId, custodialEndDecisionId,
      custodialEndFictionId, custodialEndGuardianId]
      "Das aufgrund der Sonderregelung begründete Vertretungsrecht endet"
      (.all [interimProtectionBasis f t, interimRepresentationEnded f t])]

def clarificationBranches (subject : String) (f : ClarificationFacts) : List (Branch String) :=
  let claimSource := match f.claimant with
    | .father => clarificationFatherId
    | .mother => clarificationMotherId
    | .child => clarificationChildId
    | _ => clarificationId
  let claim := clarificationClaim f
  let claimSources := if claimSource == clarificationId then [clarificationId] else [clarificationId, claimSource]
  [branching subject "k-clarification" claimSources
      "Gesetzlicher Anspruch auf Einwilligung und Duldung zur Klärung der leiblichen Abstammung" claim,
    branching subject "k-professional-requirement" [professionalStandardsId]
      "Für die gesetzlich vorgesehene Probe sind die anerkannten Grundsätze der Wissenschaft einzuhalten" claim,
    branching subject "k-court-replacement" [courtReplacementId, clarificationId, childWelfareStayId]
      "Familiengericht hat die nicht erteilte Einwilligung zu ersetzen und Duldung anzuordnen"
      (courtReplacement f),
    branching subject "k-child-welfare-stay" [childWelfareStayId]
      "Gericht setzt das Verfahren aus, solange der gesetzliche Kindeswohlgrund vorliegt"
      (welfareStay f),
    branching subject "k-report-access" [reportAccessId]
      "Einsicht in das Abstammungsgutachten oder Aushändigung einer Abschrift kann verlangt werden"
      (reportAccess f),
    branching subject "k-report-forum" [courtReportId]
      "Das Familiengericht entscheidet über die Streitigkeit zum Gutachtenzugang"
      (fact courtReportId "Eine Streitigkeit aus dem Anspruch auf Gutachtenzugang liegt vor"
        f.disputeAboutReportAccess)]

private def step (parent : String) : ParentStep := { parent, legalParentLink := .yes }

private def linealExample : KinshipFacts := {
  first := "K", second := "G", straightPath := { descendant := "K", steps := [step "M", step "G"] },
  noStraightLine := .no, mediatingPathVerified := .yes }

private def siblingExample : KinshipFacts := {
  first := "L", second := "R", sideFirstPath := { descendant := "L", steps := [step "M"] },
  sideSecondPath := { descendant := "R", steps := [step "M"] }, noStraightLine := .yes,
  mediatingPathVerified := .yes }

private def openCollateral : KinshipFacts := { siblingExample with noStraightLine := .unknown }

private def loopingPath : KinshipFacts := {
  linealExample with straightPath := { descendant := "K", steps := [step "K", step "G"] } }

private def affinityExample : AffinityFacts := {
  kinship := siblingExample, otherSpouse := "E", marriageEstablished := .yes,
  kinshipWhileMarriage := .yes, marriageDissolved := .no }

private def affinityDissolved : AffinityFacts := { affinityExample with marriageDissolved := .yes }

private def noContest : ContestFacts := {
  basedOnContest := .no, familyCourtFinal := .no, notBiologicalFather := .unknown }

private def successfulContest : ContestFacts := {
  basedOnContest := .yes, familyCourtFinal := .yes, notBiologicalFather := .yes }

private def basicParentage : ParentageFacts := {
  birth := .known 10, womanGaveBirth := .yes, candidateMarriedToMotherAtBirth := .yes,
  judicialFinding1600d := .no, judicialFinding182OneFamFG := .no, recordedFatherOrigin := .marriage,
  contest := noContest }

private def court1600d : ParentageFacts := {
  basicParentage with
  judicialFinding1600d := .yes, candidateMarriedToMotherAtBirth := .no, recordedFatherOrigin := .judicial }

private def court182 : ParentageFacts := { court1600d with judicialFinding1600d := .no, judicialFinding182OneFamFG := .yes }

private def validContest : ParentageFacts := { basicParentage with contest := successfulContest }

private def judicialOriginContest : ParentageFacts := { validContest with recordedFatherOrigin := .judicial }

private def death300 : FormerMarriageFacts := {
  dissolvedByDeathBeforeBirth := .yes, daysAfterDeath := .known 300,
  longerConception := .noneEstablished, newHusbandAtBirth := .no, successfulContestOfNewHusband := noContest }

private def death301 : FormerMarriageFacts := { death300 with daysAfterDeath := .known 301 }

private def deathExtended : FormerMarriageFacts := { death301 with longerConception := .established 315 }

private def deathExtensionOpen : FormerMarriageFacts := { death301 with longerConception := .unknown }

private def remarries : FormerMarriageFacts := { death300 with newHusbandAtBirth := .yes }

private def remarriesContested : FormerMarriageFacts := { remarries with successfulContestOfNewHusband := successfulContest }

private def ordinaryDeclaration (t : Tick) : Declaration := {
  made := .known t, actor := .person, capacity := .capable, conditional := .no, fixedTerm := .no,
  publicRecording := .yes, reservationRequirementsMet := .yes,
  representativeAuthorized := .no, representativeIsBetreuer := .no, familyApproval := .no, careCourtApproval := .no }

private def representedDeclaration (t : Tick) (capacity : Capacity) : Declaration := {
  ordinaryDeclaration t with actor := .legalRepresentative, capacity, representativeAuthorized := .yes }

private def noHealing : HealingFacts := {
  domesticEntry := noEvent, consularRecognition := noEvent, consularMotherConsent := noEvent,
  noEntryAtConsularRecord := .no, erroneousApprovalNote := .no, noInstructionByImmigrationAuthority := .no,
  adjustmentFromDomesticEntryVerified := .no, adjustmentFromConsularRecordVerified := .no,
  approvalWithdrawn := noEvent, registerNowIncorrectBecauseOfWithdrawal := .no,
  correspondingConsularTollingTrigger := .no, suspensionOrderedAndActive := .no }

private def ordinaryRecognition : RecognitionFacts := {
  acknowledgment := ordinaryDeclaration 11, birth := .known 10, existingOtherFather := .no, otherFatherOrigin := .none,
  biologicalAcknowledger := .unknown, otherFatherDeceased := .no, consentOtherFather := noDeclaration,
  motherDeceased := .no, consentMother := ordinaryDeclaration 12,
  consentChild := {
    declaration := ordinaryDeclaration 13, statutoryApprovalOfSelfConsent := noDeclaration,
    motherHasCustodyInThisRespect := .no }, otherPaternityProcedure := noEvent,
  otherPaternityProcedurePending := .no, qualifiedCourtRecord := .no, differentStatutoryClaimEffect := .no,
  immigration := { requiredUnder85a := .no, issuedAndLegallyRelevant := .no, fictionUnder85c := noEvent },
  healing := noHealing }

private def prenatalRecognition : RecognitionFacts := {
  ordinaryRecognition with acknowledgment := ordinaryDeclaration 8, consentMother := ordinaryDeclaration 9 }

private def conditionalRecognition : RecognitionFacts := {
  ordinaryRecognition with acknowledgment := { ordinaryRecognition.acknowledgment with conditional := .yes } }

private def fixedTermRecognition : RecognitionFacts := {
  ordinaryRecognition with acknowledgment := { ordinaryRecognition.acknowledgment with fixedTerm := .yes } }

private def consentRestricted : RecognitionFacts := {
  ordinaryRecognition with consentMother := { ordinaryRecognition.consentMother with fixedTerm := .yes } }

private def deceasedMother : RecognitionFacts := {
  ordinaryRecognition with motherDeceased := .yes, consentMother := noDeclaration }

private def pendingProceeding : RecognitionFacts := {
  ordinaryRecognition with otherPaternityProcedure := .known 9, otherPaternityProcedurePending := .yes }

private def proceedingStartedLater : RecognitionFacts := { pendingProceeding with otherPaternityProcedure := .known 14 }

private def courtRecord : RecognitionFacts := { pendingProceeding with qualifiedCourtRecord := .yes }

private def blockedByOtherFather : RecognitionFacts := {
  ordinaryRecognition with
  existingOtherFather := .yes, otherFatherOrigin := .marriage, biologicalAcknowledger := .no }

private def replacesOtherFather : RecognitionFacts := {
  blockedByOtherFather with biologicalAcknowledger := .yes, consentOtherFather := ordinaryDeclaration 13 }

private def otherJudicialFather : RecognitionFacts := { replacesOtherFather with otherFatherOrigin := .judicial }

private def otherFatherDead : RecognitionFacts := {
  replacesOtherFather with
  otherFatherOrigin := .formerMarriageDeath, otherFatherDeceased := .yes, consentOtherFather := noDeclaration }

private def otherFatherPrenatal : RecognitionFacts := { replacesOtherFather with consentOtherFather := ordinaryDeclaration 9 }

private def incapableFamily : RecognitionFacts := {
  ordinaryRecognition with acknowledgment := { representedDeclaration 11 .incapable with familyApproval := .yes } }

private def incapableCare : RecognitionFacts := {
  ordinaryRecognition with acknowledgment := { representedDeclaration 11 .incapable with
    representativeIsBetreuer := .yes, careCourtApproval := .yes } }

private def wrongCourtApproval : RecognitionFacts := {
  ordinaryRecognition with acknowledgment := { representedDeclaration 11 .incapable with
    representativeIsBetreuer := .yes, familyApproval := .yes } }

private def subjectToReservation : RecognitionFacts := {
  ordinaryRecognition with acknowledgment := { ordinaryRecognition.acknowledgment with reservationRequirementsMet := .no } }

private def representedMother : RecognitionFacts := {
  ordinaryRecognition with consentMother := { representedDeclaration 12 .incapable with familyApproval := .yes } }

private def incapableChild : RecognitionFacts := {
  ordinaryRecognition with consentChild := {
    ordinaryRecognition.consentChild with declaration := representedDeclaration 13 .incapable } }

private def youngerChild : RecognitionFacts := {
  ordinaryRecognition with consentChild := { ordinaryRecognition.consentChild with
    declaration := representedDeclaration 13 .limited, ageYears := some 13 } }

private def olderChild : RecognitionFacts := {
  ordinaryRecognition with consentChild := { ordinaryRecognition.consentChild with
    declaration := { ordinaryDeclaration 13 with capacity := .limited }, ageYears := some 14,
    statutoryApprovalOfSelfConsent := representedDeclaration 13 .capable } }

private def olderChildNotApproved : RecognitionFacts := {
  olderChild with consentChild := { olderChild.consentChild with statutoryApprovalOfSelfConsent := noDeclaration } }

private def olderChildFiction : RecognitionFacts := {
  olderChildNotApproved with consentChild := { olderChildNotApproved.consentChild with motherHasCustodyInThisRespect := .yes } }

private def missingRecording : RecognitionFacts := {
  ordinaryRecognition with acknowledgment := { ordinaryRecognition.acknowledgment with publicRecording := .no } }

private def immigrationMissing : RecognitionFacts := {
  ordinaryRecognition with immigration := { ordinaryRecognition.immigration with requiredUnder85a := .yes } }

private def immigrationFiction : RecognitionFacts := {
  immigrationMissing with immigration := { immigrationMissing.immigration with fictionUnder85c := .known 15 } }

private def domesticHealing : RecognitionFacts := {
  immigrationMissing with healing := { noHealing with
    domesticEntry := .known 15, adjustmentFromDomesticEntryVerified := .yes,
    firstMomentAfterDomesticPeriod := some 500 } }

private def foreignFalseNote : RecognitionFacts := {
  immigrationMissing with healing := { noHealing with
    consularRecognition := .known 11, noEntryAtConsularRecord := .yes, erroneousApprovalNote := .yes,
    adjustmentFromConsularRecordVerified := .yes, firstMomentAfterConsularPeriod := some 500 } }

private def foreignNoInstruction : RecognitionFacts := {
  foreignFalseNote with healing := { foreignFalseNote.healing with
    consularRecognition := noEvent, consularMotherConsent := .known 12,
    erroneousApprovalNote := .no, noInstructionByImmigrationAuthority := .yes } }

private def impossibleForeignEnd : RecognitionFacts := {
  foreignNoInstruction with healing := { foreignNoInstruction.healing with firstMomentAfterConsularPeriod := some 4 } }

private def activeWithdrawal : RecognitionFacts := {
  domesticHealing with healing := { domesticHealing.healing with
    approvalWithdrawn := .known 16, registerNowIncorrectBecauseOfWithdrawal := .yes } }

private def suspensiveOrder : RecognitionFacts := {
  activeWithdrawal with healing := { activeWithdrawal.healing with suspensionOrderedAndActive := .yes } }

private def consularWithdrawal : RecognitionFacts := {
  foreignFalseNote with healing := { foreignFalseNote.healing with
    approvalWithdrawn := .known 16, correspondingConsularTollingTrigger := .yes } }

private def temporaryAfterDeath : CustodialInterimFacts := {
  within85aOne := .yes, validMaternalCustodyDeclaration := .yes, validAcknowledgerCustodyDeclaration := .yes,
  maternalDeath := .known 14, maternalCustodySuspendedUnder1673One := .no,
  finalAgencyDecision := noEvent, agencyDecisionFiction := noEvent, guardianAppointed := noEvent }

private def temporaryAfterSuspension : CustodialInterimFacts := {
  temporaryAfterDeath with maternalDeath := noEvent, maternalCustodySuspendedUnder1673One := .yes }

private def endedThroughDecision : CustodialInterimFacts := { temporaryAfterDeath with finalAgencyDecision := .known 19 }

private def endedThroughFiction : CustodialInterimFacts := { temporaryAfterDeath with agencyDecisionFiction := .known 19 }

private def endedThroughGuardian : CustodialInterimFacts := { temporaryAfterDeath with guardianAppointed := .known 19 }

private def fatherRequest : ClarificationFacts := {
  claimant := .father, respondent := .mother, familyRolesEstablished := .yes, purposeBiologicalParentage := .yes,
  competentApplicationMade := .yes, clarificationProceedingPending := .yes, consentGiven := .no, childMinor := .yes,
  seriousWelfareImpairment := .no, unreasonableAfterBalancing := .no,
  claimantConsented := .no, claimantProvidedSample := .no,
  eligiblePersonCommissionedInvestigation := .no, disputeAboutReportAccess := .no }

private def motherRequest : ClarificationFacts := { fatherRequest with claimant := .mother, respondent := .child }

private def childRequest : ClarificationFacts := { fatherRequest with claimant := .child, respondent := .father }

private def strangerRequest : ClarificationFacts := { fatherRequest with claimant := .other }

private def harmfulClarification : ClarificationFacts := {
  fatherRequest with seriousWelfareImpairment := .yes, unreasonableAfterBalancing := .yes }

private def welfareOpen : ClarificationFacts := {
  harmfulClarification with unreasonableAfterBalancing := .unknown }

private def reportClaim : ClarificationFacts := {
  fatherRequest with
  claimantConsented := .yes, claimantProvidedSample := .yes,
  eligiblePersonCommissionedInvestigation := .yes, disputeAboutReportAccess := .yes }

private def reportLackingSample : ClarificationFacts := { reportClaim with claimantProvidedSample := .no }

private def unresolved (g : Guard) : Bool := !g.established true && !g.established false

theorem kinshipCases :
    (lineal linealExample).established = true ∧ linealDegree linealExample = 2 ∧
    (collateral siblingExample).established = true ∧ collateralDegree siblingExample = 2 ∧
    unresolved (collateral openCollateral) = true ∧ (lineal loopingPath).established = false := by decide

theorem affinityCases :
    (affinity affinityExample).established = true ∧ (affinity affinityDissolved).established = true ∧
    (affinityPersists affinityDissolved).established = true := by decide

theorem parentageCases :
    (maternity basicParentage 20).established = true ∧
    (maritalPaternityGround basicParentage 20).established = true ∧
    (judicialPaternity court1600d 20).established = true ∧ (judicialPaternity court182 20).established = true ∧
    (paternityContestedEffect validContest 20).established = true ∧
    (paternityContestedEffect judicialOriginContest 20).established = false := by decide

theorem deathAndRemarriageCases :
    (formerFather death300).established = true ∧ (formerFather death301).established = false ∧
    (formerFather deathExtended).established = true ∧ unresolved (formerFather deathExtensionOpen) = true ∧
    (laterHusbandPriority remarries).established = true ∧ (formerFather remarries).established = false ∧
    (formerAfterContest remarriesContested).established = true ∧ (formerFather remarriesContested).established = true := by decide

theorem ordinaryAndPrenatalCases :
    (effectiveRecognition ordinaryRecognition 20).established = true ∧
    (acknowledgmentPaternity ordinaryRecognition 20).established = true ∧
    (assertionOfEffects ordinaryRecognition 20).established = true ∧
    (beforeBirth prenatalRecognition.acknowledgment prenatalRecognition.birth prenatalId 9).established = true ∧
    (beforeBirth prenatalRecognition.consentMother prenatalRecognition.birth consentTimingId 9).established = true ∧
    (effectiveRecognition prenatalRecognition 9).established = false ∧
    (ineffectiveRecognition conditionalRecognition 20).established = true ∧
    (ineffectiveRecognition fixedTermRecognition 20).established = true := by decide

theorem consentAndProcedureCases :
    (ineffectiveRecognition consentRestricted 20).established = true ∧
    (effectiveRecognition deceasedMother 20).established = true ∧
    (ineffectiveRecognition pendingProceeding 20).established = true ∧
    (effectiveRecognition proceedingStartedLater 20).established = true ∧
    (recordedPendingException courtRecord).established = true ∧
    (effectiveRecognition courtRecord 20).established = true := by decide

theorem replacementCases :
    (ineffectiveRecognition blockedByOtherFather 20).established = true ∧
    (replacementFromBirth replacesOtherFather 20).established = true ∧
    (beforeBirth otherFatherPrenatal.consentOtherFather otherFatherPrenatal.birth otherFatherTimingId 20).established = true ∧
    (replacementFromBirth otherFatherPrenatal 20).established = true ∧
    (replacementFromBirth otherJudicialFather 20).established = false ∧
    (replacementFromBirth otherFatherDead 20).established = true := by decide

theorem adultDeclarationCases :
    (effectiveRecognition incapableFamily 20).established = true ∧
    (effectiveRecognition incapableCare 20).established = true ∧
    (ineffectiveRecognition wrongCourtApproval 20).established = true ∧
    (ineffectiveRecognition subjectToReservation 20).established = true ∧
    (effectiveRecognition representedMother 20).established = true := by decide

theorem childDeclarationCases :
    (effectiveRecognition incapableChild 20).established = true ∧
    (effectiveRecognition youngerChild 20).established = true ∧
    (effectiveRecognition olderChild 20).established = true ∧
    (ineffectiveRecognition olderChildNotApproved 20).established = true ∧
    (effectiveRecognition olderChildFiction 20).established = true := by decide

theorem formAuthorityAndHealingCases :
    (ineffectiveRecognition missingRecording 20).established = true ∧
    (ineffectiveRecognition immigrationMissing 20).established = true ∧
    (effectiveRecognition immigrationFiction 20).established = true ∧
    (effectiveRecognition domesticHealing 600).established = true ∧
    (ineffectiveRecognition domesticHealing 300).established = true ∧
    (effectiveRecognition foreignFalseNote 600).established = true ∧
    (effectiveRecognition foreignNoInstruction 600).established = true ∧
    (effectiveRecognition impossibleForeignEnd 600).established = false := by decide

theorem tollingAndReliefCases :
    (tolling activeWithdrawal.healing 20).established = true ∧
    (tolling suspensiveOrder.healing 20).established = false ∧
    (tollingSuspended suspensiveOrder.healing 20).established = true ∧
    (tolling consularWithdrawal.healing 20).established = true := by decide

theorem temporaryRepresentationCases :
    (interimRepresentation temporaryAfterDeath 20).established = true ∧
    (interimRepresentation temporaryAfterSuspension 20).established = true ∧
    (interimRepresentationEnded endedThroughDecision 20).established = true ∧
    (interimRepresentation endedThroughDecision 20).established = false ∧
    (interimRepresentation endedThroughFiction 20).established = false ∧
    (interimRepresentation endedThroughGuardian 20).established = false := by decide

theorem clarificationAndReportCases :
    (clarificationClaim fatherRequest).established = true ∧ (clarificationClaim motherRequest).established = true ∧
    (clarificationClaim childRequest).established = true ∧ (clarificationClaim strangerRequest).established = false ∧
    (courtReplacement fatherRequest).established = true ∧
    (welfareStay harmfulClarification).established = true ∧
    (courtReplacement harmfulClarification).established = false ∧
    (clarificationClaim harmfulClarification).established = true ∧ unresolved (courtReplacement welfareOpen) = true ∧
    (reportAccess reportClaim).established = true ∧ (reportAccess reportLackingSample).established = false := by decide

private def demo (id description : String) (time : Option Tick) (bs : List (Branch String))
    (issues : List String := []) : PackageCase := { id, description, asOf := time, findings := bs, issues }

private def kinCase (id text : String) (f : KinshipFacts) : PackageCase :=
  demo id text none (kinshipBranches s!"{f.first} und {f.second}" f)

private def spouseCase (id text : String) (f : AffinityFacts) : PackageCase :=
  demo id text none (affinityBranches s!"{f.otherSpouse} und {f.kinship.second}" f)

private def parentCase (id text : String) (f : ParentageFacts) : PackageCase :=
  demo id text (some 20) (parentageBranches "Kind K und bezeichnete Elternperson" f 20)

private def formerCase (id text : String) (f : FormerMarriageFacts) : PackageCase :=
  demo id text none (formerBranches "Kind K und frühere oder neue Ehe" f)

private def ackCase (id text : String) (f : RecognitionFacts) (time : Tick := 20) : PackageCase :=
  demo id text time (recognitionBranches "Anerkennung für Kind K" f time)

private def interimCase (id text : String) (f : CustodialInterimFacts) : PackageCase :=
  demo id text (some 20) (interimBranches "Vertretungsrecht für Kind K" f 20)

private def clarifyCase (id text : String) (f : ClarificationFacts) : PackageCase :=
  demo id text none (clarificationBranches "Anspruch zur Abstammungsklärung für Kind K" f)

def package : Package := {
  id := "kinship-and-parentage", title := "Verwandtschaft, Schwägerschaft und Abstammung nach §§ 1589–1599 BGB", cases := [
    kinCase "KIN-LINEAL" "Der rechtlich belegte Abstammungsweg von K zur Großmutter G enthält zwei Geburten." linealExample,
    kinCase "KIN-COLLATERAL" "L und R stammen von derselben dritten Person ab und sind ausdrücklich nicht in gerader Linie verwandt." siblingExample,
    kinCase "KIN-LINE-OPEN" "Die gemeinsame Vorfahrin ist belegt, die Abgrenzung zur geraden Linie ist offen." openCollateral,
    kinCase "KIN-LOOP" "Der eingegebene Abstammungsweg enthält eine Person zweimal." loopingPath,
    spouseCase "KIN-AFFINITY" "E ist mit L verheiratet. Während der Ehe sind L und R als Geschwister in der Seitenlinie zweiten Grades festgestellt." affinityExample,
    spouseCase "KIN-AFFINITY-DISSOLVED" "Die Ehe zwischen E und L ist aufgelöst. Die Schwägerschaft zu R war während der Ehe begründet." affinityDissolved,
    parentCase "KIN-BIRTH-AND-MARRIAGE" "Die Gebärende und der bei Geburt mit ihr verheiratete Mann sind als solche festgestellt." basicParentage,
    parentCase "KIN-COURT-BGB" "Für dieses Kind liegt eine positive Vaterschaftsfeststellung nach § 1600d vor." court1600d,
    parentCase "KIN-COURT-FAMFG" "Der rechtskräftige Beschluss enthält eine positive Vaterschaftsfeststellung nach § 182 Absatz 1 FamFG." court182,
    parentCase "KIN-CONTEST" "Das Familiengericht stellt nach Anfechtung rechtskräftig fest, dass der nach der Geburts-Ehe zugeordnete Mann nicht leiblicher Vater ist." validContest,
    parentCase "KIN-CONTEST-JUDICIAL-ORIGIN" "Die ursprünglich gerichtlich festgestellte Vaterschaft fällt nicht in die Eingangsgruppe des § 1599 Absatz 1." judicialOriginContest,
    formerCase "KIN-DEATH-300" "Das Kind wird am festgestellten 300. Tag nach dem Tod des früheren Ehemanns geboren. Eine neue Ehe fehlt." death300,
    formerCase "KIN-DEATH-301" "Am 301. Tag ohne feststehenden längeren Zeitraum trägt § 1593 die Zuordnung nicht." death301,
    formerCase "KIN-DEATH-LONGER" "Bei Geburt am 301. Tag steht ein längerer Empfängniszeitraum von 315 Tagen fest." deathExtended,
    formerCase "KIN-DEATH-PERIOD-OPEN" "Bei Geburt am 301. Tag ist noch offen, ob ein längerer Zeitraum feststeht." deathExtensionOpen,
    formerCase "KIN-NEW-MARRIAGE" "Bei Geburt greifen sowohl die Zuordnung zum verstorbenen früheren als auch zum neuen Ehemann." remarries,
    formerCase "KIN-FORMER-AFTER-CONTEST" "Die Vaterschaft des neuen Ehemanns fällt nach rechtskräftiger Anfechtungsfeststellung weg." remarriesContested,
    ackCase "KIN-ACKNOWLEDGMENT" "Anerkennung und beide erforderlichen Zustimmungen sind nach Geburt persönlich und öffentlich beurkundet abgegeben." ordinaryRecognition,
    ackCase "KIN-PRENATAL" "Anerkennung und Mutterzustimmung sind vor Geburt abgegeben. Zum Prüfzeitpunkt ist das Kind noch nicht geboren." prenatalRecognition 9,
    ackCase "KIN-CONDITIONAL" "Eine Bedingung wurde in die Anerkennung aufgenommen." conditionalRecognition,
    ackCase "KIN-TIME-LIMIT" "Die Anerkennung enthält eine Zeitbestimmung." fixedTermRecognition,
    ackCase "KIN-CONSENT-TIME-LIMIT" "Die nach § 1595 erforderliche Mutterzustimmung ist unter einer Zeitbestimmung erklärt." consentRestricted,
    ackCase "KIN-DECEASED-MOTHER" "Die Mutter ist verstorben. Kindzustimmung und die weiteren Voraussetzungen sind belegt." deceasedMother,
    ackCase "KIN-PENDING" "Das Verfahren auf Feststellung der Vaterschaft eines anderen Mannes wurde vor der Anerkennung eingeleitet und ist noch anhängig." pendingProceeding,
    ackCase "KIN-LATE-PROCEEDING" "Das konkurrierende Feststellungsverfahren begann erst nach Abgabe der Anerkennung." proceedingStartedLater,
    ackCase "KIN-COURT-RECORD" "Im anhängigen konkurrierenden Verfahren liegt eine gesetzmäßige Niederschrift nach § 180 Absatz 2 FamFG vor." courtRecord,
    ackCase "KIN-EXISTING-FATHER" "Eine andere Vaterschaft besteht. Der anerkennende Mann ist nicht der leibliche Vater." blockedByOtherFather,
    ackCase "KIN-REPLACEMENT" "Der leibliche Vater erkennt an. Der bisher über die Ehe zugeordnete Vater stimmt öffentlich beurkundet zu." replacesOtherFather,
    ackCase "KIN-REPLACEMENT-PRENATAL-CONSENT" "Der bei Geburt über die Ehe zugeordnete Vater hat seine Zustimmung bereits vor Geburt erklärt. Der leibliche Vater erkennt nach Geburt an." otherFatherPrenatal,
    ackCase "KIN-JUDICIALLY-EXISTING" "Die bestehende Vaterschaft beruht auf einer gerichtlichen Feststellung." otherJudicialFather,
    ackCase "KIN-DECEASED-FORMER-FATHER" "Der leibliche Vater erkennt an. Die bestehende aus § 1593 stammende Vaterschaft betrifft einen verstorbenen Mann." otherFatherDead,
    ackCase "KIN-INCAPABLE-FAMILY" "Ein befugter gesetzlicher Vertreter erkennt für den Geschäftsunfähigen mit Genehmigung des Familiengerichts an." incapableFamily,
    ackCase "KIN-INCAPABLE-CARE" "Ein Betreuer erkennt für den Geschäftsunfähigen mit Genehmigung des Betreuungsgerichts an." incapableCare,
    ackCase "KIN-WRONG-COURT" "Der handelnde Betreuer verfügt nur über eine familiengerichtliche Genehmigung." wrongCourtApproval,
    ackCase "KIN-RESERVATION" "Bei persönlicher Anerkennung sind die Voraussetzungen des einschlägigen Einwilligungsvorbehalts nicht erfüllt." subjectToReservation,
    ackCase "KIN-REPRESENTED-MOTHER" "Die geschäftsunfähige Mutter stimmt durch ihren befugten Vertreter nach der einschlägigen gerichtlichen Genehmigung zu." representedMother,
    ackCase "KIN-INCAPABLE-CHILD" "Der gesetzliche Vertreter des geschäftsunfähigen Kindes stimmt ohne Gerichtsentscheidung zu." incapableChild,
    ackCase "KIN-UNDER-FOURTEEN" "Für das beschränkt geschäftsfähige dreizehnjährige Kind stimmt ausschließlich der gesetzliche Vertreter zu." youngerChild,
    ackCase "KIN-FOURTEEN" "Das beschränkt geschäftsfähige vierzehnjährige Kind stimmt selbst mit Zustimmung des Vertreters zu." olderChild,
    ackCase "KIN-FOURTEEN-NO-APPROVAL" "Die erforderliche Zustimmung des gesetzlichen Vertreters zur Kindzustimmung ist nicht abgegeben und die Fiktion greift nicht." olderChildNotApproved,
    ackCase "KIN-MOTHER-FICTION" "Die in diesem Umfang sorgeberechtigte Mutter hat der Anerkennung zugestimmt. Das vierzehnjährige Kind stimmt persönlich zu." olderChildFiction,
    ackCase "KIN-FORM-DEFECT" "Die Anerkennung wurde ausdrücklich nicht öffentlich beurkundet." missingRecording,
    ackCase "KIN-AUTHORITY-MISSING" "Erforderliche Zustimmung der Ausländerbehörde ist weder erteilt noch fingiert." immigrationMissing,
    ackCase "KIN-AUTHORITY-FICTION" "Die externe Prüfung bestätigt den Eintritt der Zustimmungsfiktion des § 85c Absatz 3." immigrationFiction,
    ackCase "KIN-REGISTER-CURE" "Der rechtlich berechnete Fünfjahreszeitraum nach Registereintragung ist verstrichen." domesticHealing 600,
    ackCase "KIN-REGISTER-EARLY" "Der rechtlich berechnete Fünfjahreszeitraum nach Registereintragung läuft noch." domesticHealing 300,
    ackCase "KIN-CONSULAR-NOTE" "Die deutsche Auslandsvertretung hat die Anerkennung vor Registereintragung beurkundet und die notwendige Zustimmung fehlerhaft vermerkt." foreignFalseNote 600,
    ackCase "KIN-CONSULAR-INSTRUCTION" "Die deutsche Auslandsvertretung hat die Mutterzustimmung vor Registereintragung beurkundet. Die Beteiligten wurden nicht über die erforderliche Zustimmung belehrt." foreignNoInstruction 600,
    ackCase "KIN-CONSULAR-IMPOSSIBLE-END" "Der als Fristablauf eingetragene Zeitpunkt liegt vor der konsularischen Beurkundung." impossibleForeignEnd 600,
    ackCase "KIN-TOLLING" "Rücknahme macht die Registereintragung unrichtig. Aufschiebende Wirkung ist ausdrücklich nicht angeordnet." activeWithdrawal,
    ackCase "KIN-TOLLING-SUSPENDED" "Ein Gericht hat noch wirksame aufschiebende Wirkung gegen die Rücknahme angeordnet." suspensiveOrder,
    ackCase "KIN-CONSULAR-TOLLING" "Bei konsularischem Fristbeginn sind die Voraussetzungen entsprechender Hemmung belegt." consularWithdrawal,
    interimCase "KIN-INTERIM-DEATH" "Wirksame Sorgeerklärungen im Fall des § 85a Absatz 1 liegen vor. Die Mutter ist verstorben und kein Endereignis eingetreten." temporaryAfterDeath,
    interimCase "KIN-INTERIM-SUSPENDED-CUSTODY" "Die Sorge der Mutter ruht nach § 1673 Absatz 1. Beide erforderlichen Sorgeerklärungen sind wirksam." temporaryAfterSuspension,
    interimCase "KIN-INTERIM-DECISION" "Bestandskraft der Entscheidung der Ausländerbehörde ist eingetreten." endedThroughDecision,
    interimCase "KIN-INTERIM-FICTION" "Die Zustimmungsfiktion ist eingetreten." endedThroughFiction,
    interimCase "KIN-INTERIM-GUARDIAN" "Ein Vormund wurde auf der einschlägigen Grundlage bestellt." endedThroughGuardian,
    clarifyCase "KIN-CLARIFY-FATHER" "Der rechtliche Vater beantragt als Klärungsberechtigter die nicht erteilte Einwilligung der Mutter zu ersetzen." fatherRequest,
    clarifyCase "KIN-CLARIFY-MOTHER" "Die Mutter macht ihren Anspruch auf Klärung gegenüber dem Kind geltend." motherRequest,
    clarifyCase "KIN-CLARIFY-CHILD" "Das Kind macht seinen Anspruch gegenüber einem rechtlichen Elternteil geltend." childRequest,
    clarifyCase "KIN-CLARIFY-STRANGER" "Der Kläger gehört keiner der vorgesehenen Anspruchsrollen an." strangerRequest,
    clarifyCase "KIN-WELFARE-STAY" "Das Verfahren läuft für ein minderjähriges Kind. Erhebliche Kindeswohlbeeinträchtigung und Unzumutbarkeit nach Abwägung sind festgestellt." harmfulClarification,
    clarifyCase "KIN-WELFARE-OPEN" "Die maßgebliche Zumutbarkeit nach Kindeswohlabwägung bleibt offen." welfareOpen,
    clarifyCase "KIN-REPORT-ACCESS" "Eine einwilligende und beteiligte Person hat die Voraussetzungen des Anspruchs auf Gutachtenzugang erfüllt. Darüber besteht Streit." reportClaim,
    clarifyCase "KIN-REPORT-NO-SAMPLE" "Die Einwilligung ist belegt. Die betreffende Person hat ausdrücklich keine Probe abgegeben." reportLackingSample] }

end GermanLegalLean.BGB.KinshipAndParentage
