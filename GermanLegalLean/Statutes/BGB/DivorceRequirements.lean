import GermanLegalLean.Statutes.BGB.FamilySupport
import GermanLegalLean.Statutes.BGB.MarriageAnnulmentProcedure

namespace GermanLegalLean.BGB.DivorceRequirements

open FamilySupport
open MarriageImpediments (Key)
open KinshipAndParentage (Event)

abbrev applicationSource := "bgb.1564.1.divorce-requires-judicial-decision-on-application-by-at-least-one-spouse"
abbrev dissolutionSource := "bgb.1564.2.marriage-dissolves-when-the-divorce-decision-becomes-final"
abbrev criteriaSource := "bgb.1564.3.divorce-conditions-follow-the-subsequent-provisions"
abbrev failureSource := "bgb.1565.1.1.divorce-permitted-when-the-marriage-has-failed"
abbrev definitionSource := "bgb.1565.1.2.failure-requires-loss-of-marital-community-and-no-restoration-expected"
abbrev shortSource := "bgb.1565.2.1.before-one-year-only-on-unreasonable-hardship-in-the-other-spouse"
abbrev agreedSource := "bgb.1566.1.1.one-year-of-separation-and-mutual-application-or-respondents-consent"
abbrev threeSource := "bgb.1566.2.1.three-years-of-separation-alone-create-irrebuttable-presumption"
abbrev separationSource := "bgb.1567.1.1.no-domestic-community-and-manifest-refusal-due-to-rejection-of-marital-community"
abbrev sameHomeSource := "bgb.1567.1.2.separated-spouses-can-still-share-the-marital-home"
abbrev reconciliationSource := "bgb.1567.2.1.short-reconciliation-attempt-does-not-interrupt-or-suspend-periods-under-1566"
abbrev childrenSource := "bgb.1568.1.1.exceptionally-necessary-to-maintain-marriage-for-common-minor-children"
abbrev exceptionalSource := "bgb.1568.1.1.exceptionally-severe-hardship-to-opposing-respondent"

structure Case where
  marriage : Key
  proceeding : String
  familyCourt : String
  marriageBegan : Tick
  examinedAt : Tick
  sameMarriageExistsAtMaterialTime : Evidence := .unknown
  pinnedRulesApply : Evidence := .unknown
  deriving Repr

def Case.bound (r : Case) (source : String) : Guard := .all [
  .check "Die Ehe, zwei verschiedene Ehegatten, zuständiges Verfahren und zeitlicher Bezug sind konkret bezeichnet"
    (!r.marriage.marriage.isEmpty && !r.marriage.first.isEmpty && !r.marriage.second.isEmpty &&
      r.marriage.first != r.marriage.second && !r.proceeding.isEmpty && !r.familyCourt.isEmpty && r.marriageBegan ≤ r.examinedAt),
  fact source "Der gepinnte Normenstand gilt nach räumlich und zeitlich maßgeblicher Zuordnung für diesen konkreten Vorgang"
    r.pinnedRulesApply]

structure Petition where
  marriage : Key
  proceeding : String
  petition : String
  filedBy : String
  receivedAtCourt : Event
  receivedForThisSpecificJudicialDivorce : Evidence := .unknown
  otherRequiredProceduralConditionsVerified : Evidence := .unknown
  deriving Repr

def Petition.forApplication (p : Petition) (r : Case) (before : Tick) : Guard :=
  if p.marriage != r.marriage || p.proceeding != r.proceeding then
    gap applicationSource "Der Scheidungsantrag gehört zu genau dieser Ehe und zu dem bezeichneten Verfahren"
  else .all [r.bound applicationSource,
    .check "Der konkret bezeichnete Antrag wird von einem der beiden Ehegatten getragen"
      (r.marriage.contains p.filedBy && !p.petition.isEmpty && before ≤ r.examinedAt),
    p.receivedAtCourt.byCutoff applicationSource "Der rechtlich maßgebliche Antrag ist bis zum geprüften Zeitpunkt beim Gericht eingegangen" before,
    (match p.receivedAtCourt.time with
     | some date => .check "Scheidungsantrag wurde während der beurteilten Ehe gestellt" (r.marriageBegan ≤ date)
     | none => gap applicationSource "Der gerichtliche Eingang ist zeitlich genau zugeordnet"),
    fact applicationSource "Der zugeordnete Eingang betrifft einen Scheidungsantrag im konkreten Verfahren" p.receivedForThisSpecificJudicialDivorce,
    fact applicationSource "Die im konkreten Verfahren erforderlichen Parteivoraussetzungen, Zuständigkeit und Formalien wurden geprüft"
      p.otherRequiredProceduralConditionsVerified]

structure Decision where
  marriage : Key
  proceeding : String
  court : String
  petition : String
  judgment : String
  pronounced : Event
  legallyEffectiveFinality : Event
  judicialDecisionOfDivorceInThisCase : Evidence := .unknown
  petitionBeforePronouncementWithinSameTick : Evidence := .unknown
  finalityAfterPronouncementWithinSameTick : Evidence := .unknown
  deriving Repr

def Decision.scope (o : Decision) (r : Case) (a : Petition) : Guard :=
  if o.marriage != r.marriage || o.proceeding != r.proceeding || o.court != r.familyCourt || o.petition != a.petition then
    gap applicationSource "Scheidungsbeschluss und rechtlicher Antrag gehören zu derselben Ehe und zum zuständigen Verfahren"
  else .all [
    .check "Die konkrete richterliche Entscheidung ist identifiziert" !o.judgment.isEmpty,
    o.pronounced.byCutoff applicationSource "Die zugeordnete gerichtliche Entscheidung wurde tatsächlich getroffen" r.examinedAt,
    fact applicationSource "Die richterliche Entscheidung betrifft konkret die Scheidung gerade dieser Ehe" o.judicialDecisionOfDivorceInThisCase,
    (match a.receivedAtCourt.time,o.pronounced.time with
     | some filed,some decision => .all [a.forApplication r decision,
       if filed == decision then fact applicationSource "Der Scheidungsantrag ging innerhalb derselben Marke vor der gerichtlichen Entscheidung ein"
         o.petitionBeforePronouncementWithinSameTick
       else .check "Die Entscheidung folgt auf den maßgeblichen gerichtlichen Eingang des Antrags" (filed < decision)]
     | _,_ => gap applicationSource "Antrag und richterliche Entscheidung werden anhand der Ereignisse zeitlich zugeordnet")]

def Decision.dissolves (o : Decision) (r : Case) (a : Petition) : Guard := .all [o.scope r a,
  o.legallyEffectiveFinality.byCutoff dissolutionSource "Die konkret zugeordnete Scheidungsentscheidung ist rechtskräftig" r.examinedAt,
  match o.pronounced.time,o.legallyEffectiveFinality.time with
  | some order,some final =>
    if order == final then fact dissolutionSource "Die festgestellte Rechtskraft folgte noch innerhalb derselben Zeitmarke auf die Entscheidung"
      o.finalityAfterPronouncementWithinSameTick
    else .check "Die Rechtskraft folgt dem belegten Erlass derselben Entscheidung" (order < final)
  | _,_ => gap dissolutionSource "Die rechtlich maßgeblichen Zeitpunkte von gerichtlicher Entscheidung und Rechtskraft sind eingeordnet"]

structure Separation where
  marriage : Key
  began : Event
  livesSeparatelyInSameHome : Evidence := .unknown
  domesticCommunityNoLongerExists : Evidence := .unknown
  spouseRefusingRestoration : String
  manifestlyRefusesBecauseRejectingMaritalCommunity : Evidence := .unknown
  deriving Repr

def Separation.noHouseholdCommunity (s : Separation) : Guard :=
  if s.livesSeparatelyInSameHome == .yes && s.domesticCommunityNoLongerExists == .no then
    fact sameHomeSource "Die positiv belegte Trennung innerhalb derselben Wohnung widerspricht der ebenfalls festgestellten häuslichen Gemeinschaft" .disputed
  else .any [fact separationSource "Die häusliche Gemeinschaft zwischen den Ehegatten besteht nicht mehr"
      s.domesticCommunityNoLongerExists,
    fact sameHomeSource "Die Ehegatten haben die häusliche Gemeinschaft trotz derselben ehelichen Wohnung rechtlich aufgehoben"
      s.livesSeparatelyInSameHome]

def Separation.separated (s : Separation) (r : Case) : Guard :=
  if s.marriage != r.marriage then gap separationSource "Die konkrete Trennung gehört gerade zu dieser Ehe"
  else
    let status := Guard.all [r.bound separationSource,
      fact separationSource "Die konkret betrachtete Ehe besteht beim geprüften Trennungsstatus rechtlich" r.sameMarriageExistsAtMaterialTime,
      .check "Mindestens ein konkret bezeichneter Ehegatte lehnt die Fortführung der häuslichen Gemeinschaft ab"
        (r.marriage.contains s.spouseRefusingRestoration),
      fact separationSource "Ein Ehegatte lehnt erkennbar die Wiederherstellung ab, weil er die eheliche Lebensgemeinschaft ablehnt"
        s.manifestlyRefusesBecauseRejectingMaritalCommunity,
      s.noHouseholdCommunity]
    if status.established && s.began.occurred == .yes && s.began.time.any (r.examinedAt < ·) then
      fact separationSource "Der für diese Trennungsphase positiv belegte spätere Beginn widerspricht ihrem bereits bestätigten aktuellen Bestehen" .disputed
    else status

structure PeriodFinding where
  marriage : Key
  separatedFrom : Tick
  examinedAt : Tick
  completelyIdentifiedLegalYears : Nat
  elapsedPeriodLegallyCalculated : Evidence := .unknown
  deriving Repr

structure ReconciliationAttempt where
  marriage : Key
  separationBegan : Tick
  attempt : String
  resumedDomesticRelation : Event
  returnedToSeparateHouseholds : Event
  temporarilyLivedTogetherForAttemptAtMaritalReconciliation : Evidence := .unknown
  durationWasLegallyShortInThisCase : Evidence := .unknown
  temporalOrderWithinSameTick : Evidence := .unknown
  deriving Repr

def ReconciliationAttempt.uninterrupted (v : ReconciliationAttempt) (s : Separation) (r : Case) : Guard :=
  if v.marriage != r.marriage || v.marriage != s.marriage || s.began.time != some v.separationBegan then
    gap reconciliationSource "Der zeitlich beschriebene Versöhnungsversuch gehört zur exakt geprüften Trennungsphase"
  else .all [
    .check "Der konkrete Versöhnungsversuch ist bezeichnet" !v.attempt.isEmpty,
    v.resumedDomesticRelation.byCutoff reconciliationSource "Die Ehegatten nahmen das Zusammenleben vorübergehend tatsächlich wieder auf"
      r.examinedAt,
    v.returnedToSeparateHouseholds.byCutoff reconciliationSource "Das befristete Zusammenleben ist tatsächlich wieder beendet" r.examinedAt,
    (match v.resumedDomesticRelation.time,v.returnedToSeparateHouseholds.time with
     | some entered,some stopped => .all [
       .check "Der Versuch folgte auf den Beginn der konkret bezeichneten Trennung" (v.separationBegan < entered),
       if entered == stopped then fact reconciliationSource "Beginn und Ende des Versöhnungsversuchs sind innerhalb derselben Marke in der richtigen Reihenfolge belegt"
         v.temporalOrderWithinSameTick
       else .check "Das dokumentierte Ende des Versöhnungsversuchs liegt nach dessen Beginn" (entered < stopped)]
     | _,_ => gap reconciliationSource "Die konkrete Phase des vorübergehenden Zusammenlebens ist zeitlich bestimmt"),
    fact reconciliationSource "Das kurze Zusammenleben diente dem gesetzlich genannten Zweck, die Ehegatten zu versöhnen"
      v.temporarilyLivedTogetherForAttemptAtMaritalReconciliation,
    fact reconciliationSource "Die konkrete Dauer des vorübergehenden Zusammenlebens ist rechtlich als kürzere Zeit eingeordnet"
      v.durationWasLegallyShortInThisCase]

inductive Continuity where
  | uninterrupted (completeIntervalEstablished : Evidence)
  | withReconciliation (episodes : List ReconciliationAttempt) (otherContinuityLegallyChecked : Evidence)
  | unknown | disputed
  deriving Repr

def Continuity.countsThrough (c : Continuity) (s : Separation) (r : Case) (source : String) : Guard :=
  match c with
  | .uninterrupted all => fact source "Dieselbe Trennungsphase dauerte nachweislich rechtlich bis zum Prüfzeitpunkt an" all
  | .withReconciliation attempts other => .all [
    fact source "Sämtliche weiteren Umstände zum Fortbestand derselben Trennungsphase sind für den konkreten Zeitraum geprüft" other,
    .all (attempts.map (·.uninterrupted s r))]
  | .unknown => gap source "Der rechtliche Fortbestand oder eine Unterbrechung derselben Trennungsphase ist geklärt"
  | .disputed => fact source "Die rechtliche Kontinuität der Trennungsphase ist streitig" .disputed

structure SeparationPeriod where
  history : Separation
  continuity : Continuity
  completed : Option PeriodFinding := none
  sameCountingForSection1565DespiteReconciliationIndividuallyAssessed : Evidence := .unknown
  deriving Repr

def SeparationPeriod.counted (t : SeparationPeriod) (r : Case) (source : String) : Guard := .all [
  t.history.separated r,t.history.began.byCutoff source "Der Beginn dieser rechtlichen Trennungsphase ist zeitlich festgestellt" r.examinedAt,
  t.continuity.countsThrough t.history r source,
  (match t.continuity with
   | .withReconciliation _ _ => if source == shortSource then
       fact shortSource "Die rechtliche Berücksichtigung der Versöhnungsversuche auch bei § 1565 Absatz 2 ist für diese Trennungsphase geprüft"
         (if t.sameCountingForSection1565DespiteReconciliationIndividuallyAssessed == .no then .unknown
          else t.sameCountingForSection1565DespiteReconciliationIndividuallyAssessed)
     else .top
   | _ => .top),
  (match t.history.began.time with
   | some started =>
     if started < r.marriageBegan && t.history.began.occurred == .yes then
       fact source "Der behauptete Beginn dieser bestätigten Trennungsphase liegt vor der Eheschließung" .disputed
     else .check "Die Trennungsphase betrifft dieselbe Ehe nach deren Beginn" (r.marriageBegan ≤ started)
   | none => gap source "Beginn derselben Ehe und der Trennungsphase sind einander zugeordnet")]

def SeparationPeriod.atLeast (t : SeparationPeriod) (r : Case) (years : Nat) (source : String) : Guard := .all [
  t.counted r source,
  match t.completed with
  | some window =>
    if window.marriage != r.marriage || window.examinedAt != r.examinedAt || t.history.began.time != some window.separatedFrom then
      gap source "Der rechtlich berechnete Zeitraum gehört zu derselben Trennungsphase und dem diesem Fall zugeordneten Prüfdatum"
    else .all [fact source "Die rechtlich vollendete Zeit ist für diesen Zeitraum kalendarisch richtig bestimmt" window.elapsedPeriodLegallyCalculated,
      if window.elapsedPeriodLegallyCalculated == .yes then
        .check s!"Die konkret berechnete Dauer der Trennung erreicht {years} vollendete Jahre" (years ≤ window.completelyIdentifiedLegalYears)
      else gap source "Die rechtlich maßgebliche berechnete Dauer ist ermittelt"]
  | none => gap source "Die Anzahl der für diese Prüfung rechtlich vollendeten Trennungsjahre ist belegt"]

inductive ConsentProtocol where
  | courtRegistry (record : String) (correctlyRecorded : Evidence)
  | minutesOfOralHearing (record : String) (correctlyRecorded : Evidence)
  | otherLegallyAccepted (record : String) (forThisSpecificallyReviewedDeclaration : Evidence)
  | unknown | disputed
  deriving Repr

def ConsentProtocol.supported : ConsentProtocol → Guard
  | .courtRegistry record reliable | .minutesOfOralHearing record reliable | .otherLegallyAccepted record reliable => .all [
    .check "Die tatsächlich geprüfte prozessuale Zustimmungsform ist konkret bezeichnet" !record.isEmpty,
    fact agreedSource "Die konkrete prozessuale Erklärung ist in der rechtlich maßgeblichen Form dokumentiert" reliable]
  | .unknown => gap agreedSource "Die prozessuale Form und Aufnahme des konkret geprüften Zustimmungsakts sind geklärt"
  | .disputed => fact agreedSource "Die maßgebliche prozessuale Aufnahme der Zustimmung ist streitig" .disputed

structure RespondentConsent where
  marriage : Key
  proceeding : String
  originalPetition : String
  respondent : String
  declaration : String
  becameEffective : Event
  appliesToThisPetitionAndIsOperativeAtReview : Evidence := .unknown
  recordedForm : ConsentProtocol := .unknown
  legallyAppliesDespiteDeclarationBeforePetition : Evidence := .unknown
  petitionPrecedesConsentWithinSameTick : Evidence := .unknown
  deriving Repr

def RespondentConsent.effective (c : RespondentConsent) (r : Case) (p : Petition) : Guard :=
  if c.marriage != r.marriage || c.proceeding != r.proceeding || c.originalPetition != p.petition then
    gap agreedSource "Die konkret festgestellte Zustimmung betrifft diesen Scheidungsantrag in genau diesem gerichtlichen Verfahren"
  else .all [p.forApplication r r.examinedAt,
    .check "Die Zustimmung stammt vom zum konkreten Antrag gehörenden anderen Ehegatten"
      (r.marriage.contains c.respondent && c.respondent != p.filedBy && !c.declaration.isEmpty),
    c.becameEffective.byCutoff agreedSource "Die konkrete Zustimmung ist bis zum geprüften Zeitpunkt wirksam erklärt" r.examinedAt,
    c.recordedForm.supported,
    (match c.becameEffective.time,p.receivedAtCourt.time with
     | some consent,some petition => .all [
       .check "Die bezeichnete Zustimmung wurde während der konkret geprüften Ehe erklärt" (r.marriageBegan ≤ consent),
       if petition < consent then .top
       else if petition == consent then .any [
         fact agreedSource "Der Antrag war innerhalb derselben Zeitmarke schon eingegangen" c.petitionPrecedesConsentWithinSameTick,
         fact agreedSource "Eine frühere Erklärung gilt nach genauer rechtlicher Zuordnung auch für diesen Antrag"
           c.legallyAppliesDespiteDeclarationBeforePetition]
       else fact agreedSource "Die Erklärung vor Antragstellung gilt nach genauer rechtlicher Zuordnung auch für den späteren Scheidungsantrag"
         c.legallyAppliesDespiteDeclarationBeforePetition]
     | _,_ => gap agreedSource "Eingang des konkreten Antrags und prozessuale Zustimmung sind zeitlich zueinander eingeordnet"),
    fact agreedSource "Die konkrete Zustimmung gilt noch nach zeitlich und förmlich geprüftem Fortbestand einschließlich eines möglichen Widerrufs"
      c.appliesToThisPetitionAndIsOperativeAtReview]

inductive ResponsivePosition where
  | separatePetition (second : Petition)
  | consents (actual : RespondentConsent)
  | affirmativelyNoSeparatePetitionOrEffectiveConsent (checked : Evidence)
  | unknown | disputed
  deriving Repr

def ResponsivePosition.agrees (r : ResponsivePosition) (c : Case) (p : Petition) : Guard :=
  match r with
  | .separatePetition second => .all [p.forApplication c c.examinedAt,second.forApplication c c.examinedAt,
    .check "Die zwei Scheidungsanträge stammen von beiden verschiedenen Ehegatten und sind konkret unterschieden"
      (p.filedBy != second.filedBy && p.petition != second.petition)]
  | .consents actual => actual.effective c p
  | .affirmativelyNoSeparatePetitionOrEffectiveConsent .yes => .bottom
  | .affirmativelyNoSeparatePetitionOrEffectiveConsent .disputed | .disputed => fact agreedSource "Antrag oder Zustimmung des anderen Ehegatten sind streitig" .disputed
  | _ => gap agreedSource "Ein eigener Scheidungsantrag oder eine rechtlich wirksame Zustimmung des anderen Ehegatten ist geprüft"

structure Breakdown where
  marriage : Key
  examinedAt : Tick
  maritalCommunityNoLongerExists : Evidence := .unknown
  spousesMayRestoreCommunity : Evidence := .unknown
  deriving Repr

def Breakdown.direct (b : Breakdown) (c : Case) : Guard :=
  if b.marriage != c.marriage || b.examinedAt != c.examinedAt then
    gap definitionSource "Prognose und konkret gewürdigter Bestand der Lebensgemeinschaft betreffen diese Ehe zum maßgeblichen Zeitpunkt"
  else .all [c.bound definitionSource,
    fact definitionSource "Bei der Prüfung des Scheiterns besteht die bezeichnete Ehe rechtlich noch" c.sameMarriageExistsAtMaterialTime,
    fact definitionSource "Die eheliche Lebensgemeinschaft der Ehegatten besteht tatsächlich nicht mehr" b.maritalCommunityNoLongerExists,
    .deny (fact definitionSource "Die Ehegatten werden die konkrete eheliche Lebensgemeinschaft voraussichtlich wiederherstellen"
      b.spousesMayRestoreCommunity)]

structure EarlyHardship where
  marriage : Key
  petitioner : String
  otherSpouse : String
  petition : String
  reason : String
  examinedAt : Tick
  reasonsAreLegallyAttributedToTheOtherSpouse : Evidence := .unknown
  continuingMarriageIsUnreasonablyHardOnPetitioner : Evidence := .unknown
  deriving Repr

def EarlyHardship.applies (h : EarlyHardship) (c : Case) (p : Petition) : Guard :=
  if h.marriage != c.marriage || h.petition != p.petition || h.examinedAt != c.examinedAt then
    gap shortSource "Die außergewöhnliche Voraussetzung ist derselben Ehe, Antragsperson und gerichtlichen Prüfung zugeordnet"
  else .all [
    .check "Der konkret bezeichnete Härtegrund betrifft die verschiedene andere Eheperson und den Antragsteller"
      (c.marriage.contains h.otherSpouse && h.otherSpouse != p.filedBy && h.petitioner == p.filedBy && !h.reason.isEmpty),
    fact shortSource "Die Gründe für die hervorgehobene besondere Belastung liegen rechtlich in der Person des anderen Ehegatten"
      h.reasonsAreLegallyAttributedToTheOtherSpouse,
    fact shortSource "Die Fortsetzung gerade dieser Ehe wäre für den Antragsteller aufgrund des konkret bezeichneten Grundes unzumutbar"
      h.continuingMarriageIsUnreasonablyHardOnPetitioner]

structure ChildException where
  marriage : Key
  examinedAt : Tick
  child : String
  legallyDescendsFromBothSpousesOfThisMarriage : Evidence := .unknown
  underAgeAtTheExaminedTime : Evidence := .unknown
  retainingMarriageExceptionallyNecessaryForChildForSpecialReasons : Evidence := .unknown
  deriving Repr

def ChildException.bars (o : ChildException) (c : Case) : Guard :=
  if o.marriage != c.marriage || o.examinedAt != c.examinedAt then
    gap childrenSource "Der Kindesbelang ist derselben Ehe und dem Zeitpunkt der Entscheidung über ihre Aufrechterhaltung zugeordnet"
  else .all [
    .check "Das konkret betroffene Kind ist von beiden Ehegatten verschieden" (!o.child.isEmpty && !c.marriage.contains o.child),
    fact childrenSource "Das Kind ist rechtlich aus gerade dieser Ehe hervorgegangen" o.legallyDescendsFromBothSpousesOfThisMarriage,
    fact childrenSource "Das konkret betroffene Kind ist zum maßgeblichen Zeitpunkt minderjährig" o.underAgeAtTheExaminedTime,
    fact childrenSource "Die Aufrechterhaltung der Ehe ist im Interesse des Kindes aus genau diesen besonderen Gründen ausnahmsweise notwendig"
      o.retainingMarriageExceptionallyNecessaryForChildForSpecialReasons]

structure RespondentException where
  marriage : Key
  proceeding : String
  petition : String
  examinedAt : Tick
  respondent : String
  legallyOpposesTheDivorce : Evidence := .unknown
  extraordinaryCircumstancesCauseParticularlySevereHardship : Evidence := .unknown
  continuityRequiredEvenAfterBalancingPetitionersInterests : Evidence := .unknown
  deriving Repr

def RespondentException.bars (o : RespondentException) (c : Case) (p : Petition) : Guard :=
  if o.marriage != c.marriage || o.proceeding != c.proceeding || o.petition != p.petition || o.examinedAt != c.examinedAt then
    gap exceptionalSource "Die Härte betrifft dieselbe Ehe, ihren konkreten Scheidungsantrag und den maßgeblichen Entscheidungszeitpunkt"
  else .all [
    .check "Der tatsächlich betroffene Antragsgegner ist der andere Ehegatte" (c.marriage.contains o.respondent && o.respondent != p.filedBy),
    fact exceptionalSource "Der Antragsgegner lehnt die konkret beantragte Scheidung ab" o.legallyOpposesTheDivorce,
    fact exceptionalSource "Die konkret geprüfte schwere Härte folgt aus außergewöhnlichen Umständen" o.extraordinaryCircumstancesCauseParticularlySevereHardship,
    fact exceptionalSource "Die Aufrechterhaltung der Ehe erscheint ausnahmsweise auch unter Berücksichtigung der Belange des Antragstellers rechtlich geboten"
      o.continuityRequiredEvenAfterBalancingPetitionersInterests]

structure Obstacles where
  children : List ChildException
  childrenCheckedForThisCase : Evidence := .unknown
  respondent : Option RespondentException := none
  respondentGroundReviewedAndRuledOut : Evidence := .unknown
  deriving Repr

def Obstacles.childrenFor (o : Obstacles) (c : Case) (k : ChildException) : Guard :=
  let records := (o.children.filter fun e => e.child == k.child && e.examinedAt == k.examinedAt && e.marriage == k.marriage).map (·.bars c)
  if records.any (·.established) && records.any (·.established false) then
    fact childrenSource "Beim selben Kind und zu derselben Bewertungszeit sind die Voraussetzungen der konkret beanspruchten Ausnahmelage gegenläufig belegt" .disputed
  else .any records

def Obstacles.bars (o : Obstacles) (c : Case) (p : Petition) : Guard :=
  .any ((o.children.map (o.childrenFor c)) ++ [
    (match o.childrenCheckedForThisCase with
     | .yes => .bottom
     | .disputed => fact childrenSource "Der vollständige für die gesetzliche Ausnahme maßgebliche Kindesbestand ist streitig" .disputed
     | _ => gap childrenSource "Die möglicherweise von den gesetzlichen Kindesbelangen erfassten Kinder sind vollständig bestimmt"),
    (match o.respondent with
     | some h => h.bars c p
     | none =>
       match o.respondentGroundReviewedAndRuledOut with
       | .yes => .bottom
       | .disputed => fact exceptionalSource "Die außergewöhnliche Härte für den Antragsgegner ist streitig" .disputed
       | _ => gap exceptionalSource "Der andere Ehegatte und ein gegebenenfalls einschlägiger Härtegrund wurden geprüft")])

structure Merits where
  context : Case
  petition : Petition
  period : SeparationPeriod
  opposition : ResponsivePosition
  breakdown : Breakdown
  earlyHardship : Option EarlyHardship := none
  earlyHardshipReviewedAndRuledOut : Evidence := .unknown
  exceptions : Obstacles
  deriving Repr

def Merits.positionsConsistent (m : Merits) : Guard :=
  let wouldAgree := m.opposition.agrees m.context m.petition
  match m.exceptions.respondent with
  | some opposes =>
    if opposes.marriage == m.context.marriage && opposes.proceeding == m.context.proceeding &&
        opposes.petition == m.petition.petition && opposes.examinedAt == m.context.examinedAt &&
        m.context.marriage.contains opposes.respondent && opposes.respondent != m.petition.filedBy &&
        opposes.legallyOpposesTheDivorce == .yes && wouldAgree.established then
      fact agreedSource "Zustimmung beziehungsweise eigener Antrag und Ablehnung des Antragsgegners sind zum selben Verfahren und Zeitpunkt gegensätzlich belegt" .disputed
    else .top
  | none => .top

def Merits.yearlyPresumption (m : Merits) : Guard := .all [
  m.period.atLeast m.context 1 agreedSource,m.positionsConsistent,m.opposition.agrees m.context m.petition]

def Merits.triennialPresumption (m : Merits) : Guard :=
  m.period.atLeast m.context 3 threeSource

def Merits.failure (m : Merits) : Guard := .any [m.breakdown.direct m.context,m.yearlyPresumption,m.triennialPresumption]

def Merits.hardship (m : Merits) : Guard :=
  match m.earlyHardship with
  | some h => h.applies m.context m.petition
  | none => match m.earlyHardshipReviewedAndRuledOut with
    | .yes => .bottom
    | .disputed => fact shortSource "Der konkret mögliche Grund für eine Scheidung vor Ablauf eines Jahres ist streitig" .disputed
    | _ => gap shortSource "Der gesetzlich beschränkte Härtefall vor Ablauf eines Trennungsjahres ist für diese Ehe geprüft"

def Merits.permitsDivorce (m : Merits) : Guard := .all [
  m.context.bound criteriaSource,
  fact criteriaSource "Bei der Prüfung der Scheidungsvoraussetzungen besteht die konkret bezeichnete Ehe rechtlich noch"
    m.context.sameMarriageExistsAtMaterialTime,
  m.petition.forApplication m.context m.context.examinedAt,m.positionsConsistent,
  m.failure,.any [m.period.atLeast m.context 1 shortSource,m.hardship],
  .deny (m.exceptions.bars m.context m.petition)]

def Merits.rules (m : Merits) (decision : Option Decision := none) : List (Branch String) :=
  let r := m.context
  let subject := r.marriage.marriage ++ " / " ++ r.proceeding
  let time := some r.examinedAt
  let determined := decision.elim
    (gap applicationSource "Eine konkrete richterliche Scheidungsentscheidung ist gesondert geprüft") (·.scope r m.petition)
  let final := decision.elim
    (gap dissolutionSource "Rechtskraft und tatsächliche Auflösung der konkret bezeichneten Ehe werden getrennt ermittelt") (·.dissolves r m.petition)
  let petition := m.petition.forApplication r r.examinedAt
  let reconciliations := match m.period.continuity with
    | .withReconciliation entries _ => entries.map fun v => emit "versoehnungsversuch-hemmt-trennungsfrist-nicht" v.attempt
        "Die konkret belegte kurze Wiederaufnahme des Zusammenlebens zum Zweck der Versöhnung unterbricht oder hemmt die Fristen des § 1566 nicht."
        [reconciliationSource] (v.uninterrupted m.period.history r) v.returnedToSeparateHouseholds.time
    | _ => []
  reconciliations ++
  [emit "scheidungsantrag-oder-richterliche-entscheidung" subject
     "Die konkret belegte gerichtliche Scheidungsentscheidung folgt auf den Antrag mindestens eines Ehegatten."
     [applicationSource] determined (decision.bind (·.pronounced.time)),
   emit "ehe-mit-rechtskraft-der-konkreten-scheidungsentscheidung-aufgeloest" subject
     "Die Ehe wurde mit der Rechtskraft der bezeichneten richterlichen Entscheidung aufgelöst."
     [dissolutionSource] final (decision.bind (·.legallyEffectiveFinality.time)),
   emit "unmittelbarer-befund-des-scheiterns" subject
     "Die eheliche Lebensgemeinschaft besteht nicht mehr, und ihre Wiederherstellung ist aufgrund der konkreten Prognose nicht zu erwarten."
     [failureSource,definitionSource] (m.breakdown.direct r) time,
   emit "unwiderlegbare-vermutung-nach-einem-jahr-mit-antraegen-oder-zustimmung" subject
     "Die tatsächliche Trennungsdauer und die konkret zugeordneten Verfahrenshandlungen tragen die unwiderlegbare gesetzliche Vermutung des Scheiterns."
     [agreedSource] m.yearlyPresumption time,
   emit "unwiderlegbare-vermutung-nach-drei-trennungsjahren" subject
     "Die festgestellte Trennung seit drei Jahren trägt die unwiderlegbare gesetzliche Vermutung des Scheiterns."
     [threeSource] m.triennialPresumption time,
   emit "rechtliche-trennung-der-ehegatten" subject
     "Die konkret geprüfte häusliche Gemeinschaft ist bei erkennbarer Ablehnung ihrer Wiederherstellung aufgehoben. Eine Trennung innerhalb derselben Wohnung kann ausreichen."
     [separationSource,sameHomeSource] (m.period.history.separated r) time,
   emit "besondere-haerte-vor-einem-vollendeten-trennungsjahr" subject
     "Der für die konkret beantragte Scheidung vor einem vollendeten Trennungsjahr maßgebliche besondere Härtegrund ist belegt."
     [shortSource] (.all [petition,.deny (m.period.atLeast r 1 shortSource),m.hardship]) time,
   emit "ausnahmsweise-gebotene-aufrechterhaltung-der-ehe" subject
     "Die konkret durch Kindesbelange oder Härte für den ablehnenden Antragsgegner belegte Ausnahmelage steht der Scheidung derzeit entgegen."
     [childrenSource,exceptionalSource] (.all [petition,m.failure,m.exceptions.bars r m.petition]) time,
   emit "voraussetzungen-der-beantragten-scheidung-stuetzen-eine-entscheidung" subject
     "Die gesetzlichen materiellen Voraussetzungen stützen die beantragte Scheidung zum überprüften Zeitpunkt."
     [criteriaSource,failureSource,shortSource,agreedSource,threeSource,childrenSource,exceptionalSource]
     m.permitsDivorce time]

end GermanLegalLean.BGB.DivorceRequirements
