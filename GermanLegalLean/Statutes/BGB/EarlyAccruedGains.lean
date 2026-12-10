import GermanLegalLean.Statutes.BGB.MaritalPropertyAdministration

namespace GermanLegalLean.BGB.EarlyAccruedGains

open FamilySupport MaritalPropertyAdministration
open MarriageImpediments (Key)
open KinshipAndParentage (Event)

abbrev earlyPaymentSource := "bgb.1385.1.early-equalization-with-early-termination"
abbrev yearsSource := "bgb.1385.1.1.three-years-of-living-apart"
abbrev jeopardySource := "bgb.1385.1.2.threat-of-specified-transaction-and-seriously-jeopardized-claim"
abbrev misconductSource := "bgb.1385.1.3.persisting-culpable-neglect-of-economic-duties"
abbrev refusalNowSource := "bgb.1385.1.4.persistent-unjustified-refusal-to-disclose"
abbrev priorRefusalSource := "bgb.1385.1.4.persistent-refusal-until-disclosure-application"
abbrev earlyDissolutionSource := "bgb.1386.1.either-spouse-can-demand-early-dissolution"
abbrev separationOfPropertySource := "bgb.1388.1.final-decision-establishes-separation-of-property"

structure Context where
  regime : Regime
  docket : String
  applicant : String
  otherSpouse : String
  currentAssessment : Tick
  communityStillInEffectThen : Evidence := .unknown
  prospectiveEqualizationCreditor : Evidence := .unknown
  deriving Repr

def Context.bound (c : Context) (source : String) : Guard := .all [
  c.regime.operative source,c.regime.marriage.between c.applicant c.otherSpouse source,
  .check "Das Begehren wird für genau diese Zugewinngemeinschaft und einen Zeitraum geprüft, in dem sie noch bestehen kann"
    (!c.docket.isEmpty && c.regime.regimeReviewAt ≤ c.currentAssessment && c.currentAssessment ≤ c.regime.marriage.asOf),
  fact source "Diese Zugewinngemeinschaft besteht zum maßgeblichen Prüfzeitpunkt fort"
    c.communityStillInEffectThen]

def Context.subject (c : Context) : String :=
  c.regime.marriage.marriage.marriage ++ " / " ++ c.docket ++ " / " ++ c.applicant ++ " gegen " ++ c.otherSpouse

structure LongSeparation where
  marriage : Key
  began : Event
  threeYearsCompleteSince : Option Tick := none
  threeYearBoundaryLegallyCalculated : Evidence := .unknown
  legallyStillApartSinceStartingPoint : Evidence := .unknown
  deriving Repr

def LongSeparation.applies (s : LongSeparation) (c : Context) : Guard := .all [
  .check "Getrenntleben betrifft genau diese Ehe" (s.marriage == c.regime.marriage.marriage),
  s.began.byCutoff yearsSource "Für dieses Getrenntleben ist der rechtlich maßgebliche Beginn bestimmt" c.currentAssessment,
  fact yearsSource "Die Ehegatten leben seit dem rechtlich maßgeblichen Beginn weiterhin getrennt"
    s.legallyStillApartSinceStartingPoint,
  (match s.began.time,s.threeYearsCompleteSince with
  | some started,some matured => .all [
    .check "Getrenntleben begann während der bezeichneten Ehe" (c.regime.marriedAt ≤ started),
    .check "Der zugeordnete Dreijahresstichtag folgt auf den rechtlichen Beginn" (started < matured),
    (match s.threeYearBoundaryLegallyCalculated with
    | .yes => .check "Am Prüfzeitpunkt sind seit dem Beginn mindestens drei Jahre vollendet" (matured ≤ c.currentAssessment)
    | .disputed => fact yearsSource "Die Dreijahresberechnung ist streitig" .disputed
    | _ => gap yearsSource "Der Dreijahresstichtag ist kalenderrechtlich für das Getrenntleben ermittelt")]
  | _,_ => gap yearsSource "Der Zeitpunkt, an dem die Dreijahresgrenze rechtlich erreicht ist, ist festgestellt")]

inductive AnticipatedAct where
  | assetsAsAWhole
  | gratuitousTransfer
  | waste
  | disadvantageousAction
  deriving Repr

def AnticipatedAct.description : AnticipatedAct → String
  | .assetsAsAWhole => "Verpflichtung oder Verfügung über Vermögen im Ganzen nach § 1365"
  | .gratuitousTransfer => "unentgeltliche Zuwendung nach § 1375 Absatz 2 Satz 1 Nummer 1"
  | .waste => "Verschwendung nach § 1375 Absatz 2 Satz 1 Nummer 2"
  | .disadvantageousAction => "Benachteiligungshandlung nach § 1375 Absatz 2 Satz 1 Nummer 3"

structure Jeopardy where
  marriage : Key
  proceeding : String
  act : String
  affectedParty : String
  kind : AnticipatedAct
  actLegallyOfThisKind : Evidence := .unknown
  actIsReasonablyFeared : Evidence := .unknown
  fulfillmentSeriouslyEndangeredByThisAct : Evidence := .unknown
  actHasAlreadyTakenPlaceByReview : Evidence := .unknown
  correspondingApplicationForOtherCreditorConfirmed : Evidence := .unknown
  deriving Repr

def Jeopardy.applies (j : Jeopardy) (c : Context) (forDissolutionOnly : Bool := false) : Guard := .all [
  .check "Die Gefährdung betrifft genau den möglichen Ausgleich dieser Ehe und eine bestimmte Handlung"
    (j.marriage == c.regime.marriage.marriage && j.proceeding == c.docket &&
      j.marriage.contains j.affectedParty && !j.act.isEmpty),
  (if j.affectedParty == c.applicant then .top
   else if forDissolutionOnly then fact earlyDissolutionSource
     "Die Gefährdung der Forderung des anderen Ehegatten ist in entsprechender Anwendung gerade für diesen Aufhebungsantrag rechtlich erheblich"
     j.correspondingApplicationForOtherCreditorConfirmed
   else .bottom),
  fact jeopardySource s!"Die befürchtete Handlung fällt unter {j.kind.description}" j.actLegallyOfThisKind,
  fact jeopardySource "Diese konkret zugeordnete Handlung ist zu befürchten" j.actIsReasonablyFeared,
  .deny (fact jeopardySource "Diese konkrete Handlung ist im Prüfzeitpunkt bereits vollständig vorgenommen" j.actHasAlreadyTakenPlaceByReview),
  fact jeopardySource "Durch die befürchtete Handlung ist die Erfüllung gerade dieser Ausgleichsforderung erheblich gefährdet"
    j.fulfillmentSeriouslyEndangeredByThisAct]

structure EconomicNeglect where
  marriage : Key
  obligor : String
  duty : String
  maritalEconomicDutyNeglectedForLongTime : Evidence := .unknown
  culpable : Evidence := .unknown
  unlikelyToFulfillLater : Evidence := .unknown
  deriving Repr

def EconomicNeglect.applies (n : EconomicNeglect) (c : Context) : Guard := .all [
  .check "Wirtschaftliche Verpflichtung betrifft den anderen Ehegatten in dieser Ehe"
    (n.marriage == c.regime.marriage.marriage && n.obligor == c.otherSpouse && !n.duty.isEmpty),
  fact misconductSource "Die bezeichnete wirtschaftliche Verpflichtung aus dem ehelichen Verhältnis wurde längere Zeit nicht erfüllt"
    n.maritalEconomicDutyNeglectedForLongTime,
  fact misconductSource "Diese längerfristige Nichterfüllung war schuldhaft" n.culpable,
  fact misconductSource "Es ist anzunehmen, dass der Verpflichtete die bezeichnete Verpflichtung auch künftig nicht erfüllen wird"
    n.unlikelyToFulfillLater]

structure DisclosureRequest where
  id : String
  requested : Event
  legallyThisApplicantRequestsDisclosureOfOtherSpouse : Evidence := .unknown
  deriving Repr

structure PersistentRefusal where
  marriage : Key
  appellant : String
  obligor : String
  caseId : String
  refusalNowPersistent : Evidence := .unknown
  sufficientReasonForCurrentRefusal : Evidence := .unknown
  earlierRequest : Option DisclosureRequest := none
  persistentlyRefusedBeforeAndUntilRequest : Evidence := .unknown
  sufficientReasonForPriorRefusal : Evidence := .unknown
  deriving Repr

def PersistentRefusal.bound (r : PersistentRefusal) (c : Context) : Guard :=
  .check "Auskunftsverweigerung betrifft das bezeichnete Begehren desselben Ehegatten gegen den anderen Ehegatten"
    (r.marriage == c.regime.marriage.marriage && r.caseId == c.docket &&
      r.appellant == c.applicant && r.obligor == c.otherSpouse)

def PersistentRefusal.now (r : PersistentRefusal) (c : Context) : Guard := .all [
  r.bound c,
  fact refusalNowSource "Der andere Ehegatte verweigert die Information über den Bestand seines Vermögens beharrlich"
    r.refusalNowPersistent,
  .deny (fact refusalNowSource "Ein ausreichender Grund für diese Verweigerung liegt vor" r.sufficientReasonForCurrentRefusal)]

def PersistentRefusal.untilRequest (r : PersistentRefusal) (c : Context) : Guard := .all [
  r.bound c,
  fact priorRefusalSource "Der andere Ehegatte hat sich beharrlich bis zur Stellung des Auskunftsantrags geweigert"
    r.persistentlyRefusedBeforeAndUntilRequest,
  .deny (fact priorRefusalSource "Ein ausreichender Grund für die frühere Verweigerung liegt vor" r.sufficientReasonForPriorRefusal),
  match r.earlierRequest with
  | some a => .all [
    .check "Der konkrete frühere Auskunftsantrag ist identifiziert" !a.id.isEmpty,
    a.requested.byCutoff priorRefusalSource "Der bezeichnete frühere Auskunftsantrag wurde wirksam gestellt" c.currentAssessment,
    (match a.requested.time with
    | some requestedAt => .check "Der frühere Auskunftsantrag betrifft bereits verheiratete Ehegatten"
        (c.regime.marriedAt ≤ requestedAt)
    | none => gap priorRefusalSource "Zeitpunkt des konkret zugeordneten Auskunftsantrags"),
    fact priorRefusalSource "Der frühere Antrag betrifft die Auskunft dieses Ehegatten über das Vermögen des anderen"
      a.legallyThisApplicantRequestsDisclosureOfOtherSpouse]
  | none => gap priorRefusalSource "Ein zugeordneter Auskunftsantrag mit bestimmtem Zeitpunkt ist festgestellt"]

inductive Ground where
  | separation (f : LongSeparation)
  | danger (f : Jeopardy)
  | default (f : EconomicNeglect)
  | refusal (f : PersistentRefusal)
  deriving Repr

def Ground.supports (g : Ground) (c : Context) (forDissolutionOnly : Bool) : Guard :=
  match g with
  | .separation f => f.applies c
  | .danger f => f.applies c forDissolutionOnly
  | .default f => f.applies c
  | .refusal f => .any [f.now c,f.untilRequest c]

def Ground.rules (g : Ground) (c : Context) : List (Branch String) :=
  let caseAt := some c.currentAssessment
  match g with
  | .separation f =>
    [emit "vorzeitige-aufhebung-nach-drei-jahren-getrenntleben" c.subject
      "Das seit mindestens drei Jahren andauernde Getrenntleben trägt den bezeichneten gesetzlichen Grund."
      [yearsSource] (.all [c.bound yearsSource,f.applies c]) caseAt]
  | .danger f =>
    [emit "vorzeitige-aufhebung-wegen-erheblicher-gefaehrdung" c.subject
      "Die konkrete befürchtete Handlung gefährdet die Erfüllung des Ausgleichsanspruchs erheblich."
      [jeopardySource] (.all [c.bound jeopardySource,f.applies c]) caseAt]
  | .default f =>
    [emit "vorzeitige-aufhebung-wegen-voraussichtlich-fortdauernder-pflichtverletzung" c.subject
      "Die längerfristige schuldhafte Verletzung wirtschaftlicher Ehepflichten lässt weitere Nichterfüllung erwarten."
      [misconductSource] (.all [c.bound misconductSource,f.applies c]) caseAt]
  | .refusal f =>
    [emit "vorzeitige-aufhebung-wegen-aktueller-beharrlicher-auskunftsverweigerung" c.subject
      "Die gegenwärtige beharrliche Verweigerung der Auskunft erfolgt ohne ausreichenden Grund."
      [refusalNowSource] (.all [c.bound refusalNowSource,f.now c]) caseAt,
     emit "vorzeitige-aufhebung-wegen-frueherer-beharrlicher-auskunftsverweigerung" c.subject
      "Der andere Ehegatte hat sich ohne ausreichenden Grund bis zur bezeichneten Auskunftsantragstellung beharrlich geweigert."
      [priorRefusalSource] (.all [c.bound priorRefusalSource,f.untilRequest c]) caseAt]

structure Review where
  context : Context
  grounds : List Ground
  applicableGroundsFullyReviewed : Evidence := .unknown
  deriving Repr

def Review.ground (r : Review) (forDissolutionOnly : Bool := false) : Guard :=
  let supported := Guard.any (r.grounds.map (·.supports r.context forDissolutionOnly))
  if supported.established false && r.applicableGroundsFullyReviewed != .yes then
    if r.applicableGroundsFullyReviewed == .disputed then fact earlyPaymentSource "Vollständigkeit der gesetzlichen Antragsgründe ist streitig" .disputed
    else gap earlyPaymentSource "Die weiteren gesetzlichen Antragsgründe sind für diesen Ehegatten geprüft"
  else supported

def Review.earlySettlement (r : Review) : Guard := .all [
  r.context.bound earlyPaymentSource,
  fact earlyPaymentSource "Der Antragsteller ist hinsichtlich des vorauszuberechnenden Zugewinnausgleichs ausgleichsberechtigt"
    r.context.prospectiveEqualizationCreditor,
  r.ground]

def Review.earlyDissolution (r : Review) : Guard :=
  .all [r.context.bound earlyDissolutionSource,r.ground true]

def Review.rules (r : Review) : List (Branch String) :=
  let c := r.context
  [emit "berechtigter-kann-vorzeitigen-zugewinnausgleich-verlangen" c.subject
    "Der ausgleichsberechtigte Ehegatte kann vorzeitigen Ausgleich bei vorzeitiger Aufhebung der Zugewinngemeinschaft verlangen."
    [earlyPaymentSource] r.earlySettlement (some c.currentAssessment),
   emit "ehegatte-kann-vorzeitige-aufhebung-verlangen" c.subject
    "Der Ehegatte kann nach entsprechender Anwendung der gesetzlichen Gründe die vorzeitige Aufhebung der Zugewinngemeinschaft verlangen."
    [earlyDissolutionSource] r.earlyDissolution (some c.currentAssessment)] ++
  r.grounds.flatMap (·.rules c)

inductive ReliefKind where
  | equalizationUponEarlyDissolution | earlyDissolutionOnly
  deriving BEq, Repr

structure Filing where
  marriage : Key
  docket : String
  application : String
  applicant : String
  kind : ReliefKind
  filed : Event
  qualifyingFilingUnder1385Or1386 : Evidence := .unknown
  deriving Repr

def Filing.bound (f : Filing) (c : Context) (source : String) (untilTime : Tick) : Guard := .all [
  .check "Der konkrete Antrag ist derselben Ehe, derselben Akte und dem bezeichneten Antragsteller zugeordnet"
    (f.marriage == c.regime.marriage.marriage && f.docket == c.docket && f.applicant == c.applicant && !f.application.isEmpty),
  f.filed.byCutoff source "Der bezeichnete Antrag ist bis zum Prüfzeitpunkt gestellt" untilTime,
  (match f.filed.time with
  | some date => .check "Der Antrag wurde während der bezeichneten Ehe erhoben" (c.regime.marriedAt ≤ date)
  | none => gap source "Die Zeit der konkret maßgeblichen Antragstellung ist bestimmt"),
  fact source "Der Antrag ist ein für dieses Verfahren rechtlich zugeordneter Antrag nach § 1385 oder § 1386"
    f.qualifyingFilingUnder1385Or1386]

structure FinalOrder where
  marriage : Key
  application : String
  order : String
  decided : Event
  final : Event
  legallyTerminatesCommunityEarly : Evidence := .unknown
  deriving Repr

def FinalOrder.terminates (o : FinalOrder) (f : Filing) (c : Context) : Guard := .all [
  c.regime.operative separationOfPropertySource,
  c.regime.marriage.between c.applicant c.otherSpouse separationOfPropertySource,
  f.bound c separationOfPropertySource c.regime.marriage.asOf,
  .check "Aufhebungsentscheidung betrifft genau diese Ehe und das jeweils bezeichnete Begehren"
    (o.marriage == f.marriage && o.application == f.application && !o.order.isEmpty),
  o.decided.byCutoff separationOfPropertySource "Die aufhebende Entscheidung ist ergangen" c.regime.marriage.asOf,
  o.final.byCutoff separationOfPropertySource "Die konkret bezeichnete Entscheidung ist rechtskräftig" c.regime.marriage.asOf,
  (match f.filed.time,o.decided.time,o.final.time with
  | some filedAt,some decisionAt,some finalAt =>
    .check "Antrag, Entscheidung und Rechtskraft folgen in dieser Reihenfolge" (filedAt ≤ decisionAt && decisionAt ≤ finalAt)
  | _,_,_ => gap separationOfPropertySource "Antragstellung, Entscheidung und ihre Rechtskraft sind zeitlich zugeordnet"),
  fact separationOfPropertySource "Gerade diese rechtskräftige Entscheidung hebt die konkrete Zugewinngemeinschaft vorzeitig auf"
    o.legallyTerminatesCommunityEarly]

def FinalOrder.rule (o : FinalOrder) (f : Filing) (c : Context) : Branch String :=
  emit "guetertrennung-mit-rechtskraft-der-vorzeitigen-aufhebung" (c.subject ++ " / " ++ o.order)
    "Mit Rechtskraft der Entscheidung über die vorzeitige Aufhebung tritt für dieses Ehepaar Gütertrennung ein."
    [separationOfPropertySource] (o.terminates f c) o.final.time

end GermanLegalLean.BGB.EarlyAccruedGains
