import GermanLegalLean.Statutes.BGB.DivorceRequirements
import GermanLegalLean.Statutes.BGB.Form

namespace GermanLegalLean.BGB.PostDivorceAgreement

open FamilySupport
open MarriageImpediments (Key)
open KinshipAndParentage (Event)

abbrev agreementSource := "bgb.1585c.1.spouses-may-agree-on-post-divorce-maintenance"
abbrev notarialSource := "bgb.1585c.2.agreement-before-final-divorce-must-be-notarized"
abbrev judicialSource := "bgb.1585c.3.record-in-matrimonial-proceeding-before-the-process-court"
abbrev judicial127a := "bgb.127a.1.judicial-settlement-record"
abbrev nullity125 := "bgb.125.1.statutory-form-invalidity"

structure Context where
  marriage : Key
  marriedAt : Tick
  assessedAt : Tick
  pinnedBGBRulesApply : Evidence := .unknown
  deriving Repr

def Context.binds (c : Context) : Guard := .all [
  .check "Die nacheheliche Unterhaltsvereinbarung ist den beiden konkret bezeichneten Ehepersonen zugeordnet"
    (!c.marriage.marriage.isEmpty && !c.marriage.first.isEmpty && !c.marriage.second.isEmpty &&
      c.marriage.first != c.marriage.second && c.marriedAt ≤ c.assessedAt),
  fact agreementSource "Für die konkret bezeichnete Sache gilt die gepinnte Rechtslage des BGB" c.pinnedBGBRulesApply]

structure AgreementKey where
  marriage : Key
  contract : String
  portion : String
  deriving BEq, Repr

structure Agreement where
  key : AgreementKey
  concludedAt : Event
  exactPostDivorceMaintenanceWasAgreedByTheseSpouses : Evidence := .unknown
  concludedBeforeFinalityWithinSameTick : Evidence := .unknown
  prospectivelyAndLawfullyAgreedForThisLaterMarriage : Evidence := .unknown
  deriving Repr

def Agreement.relates (a : Agreement) (c : Context) : Guard :=
  if a.key.marriage != c.marriage || a.key.contract.isEmpty || a.key.portion.isEmpty then
    gap agreementSource "Ehe, Klausel und vereinbarter nachehelicher Unterhalt sind demselben Geschäft zugeordnet"
  else c.binds

def Agreement.scope (a : Agreement) (c : Context) : Guard := .all [a.relates c,
  a.concludedAt.byCutoff agreementSource "Die bezeichnete Vereinbarung über den nachehelichen Unterhalt wurde tatsächlich geschlossen" c.assessedAt,
  (match a.concludedAt.time with
   | some date =>
     if c.marriedAt ≤ date then .top
     else fact agreementSource "Die vorweggenommene Unterhaltsvereinbarung wurde rechtlich für genau diese später tatsächlich geschlossene Ehe getroffen"
       a.prospectivelyAndLawfullyAgreedForThisLaterMarriage
   | none => gap agreementSource "Die Unterhaltsvereinbarung ist einem rechtlichen Abschlusszeitpunkt zugeordnet"),
  fact agreementSource "Der übereinstimmende Inhalt genau dieser Vertragserklärungen betrifft den Unterhalt für die Zeit nach der Scheidung"
    a.exactPostDivorceMaintenanceWasAgreedByTheseSpouses]

inductive DivorceTiming where
  | confirmed (c : DivorceRequirements.Case) (p : DivorceRequirements.Petition) (d : DivorceRequirements.Decision)
  | notFinalThrough (marriage : Key) (asOf : Tick) (noEffectiveFinalDissolutionByThen : Evidence)
  | unknown
  deriving Repr

def DivorceTiming.agreementPrecedesFinality (t : DivorceTiming) (a : Agreement) (c : Context) : Guard :=
  match a.concludedAt.time with
  | none => gap notarialSource "Der Abschlusszeitpunkt ist bekannt"
  | some concluded =>
    match t with
    | .confirmed dc p d =>
      if dc.marriage != c.marriage || dc.marriageBegan != c.marriedAt || c.assessedAt < dc.examinedAt then
        gap notarialSource "Der rechtskräftige Beschluss gehört zu genau dieser Ehe und zum geprüften Zeitpunkt"
      else
        let judicial := d.dissolves dc p
        if !judicial.established then
          if judicial.gaps.any (·.evidence == .disputed) then
            fact notarialSource "Der maßgebliche Ablauf des konkreten Scheidungsverfahrens ist streitig" .disputed
          else gap notarialSource "Der behauptete Zeitpunkt der Scheidungsrechtskraft steht für diese Ehe noch nicht fest"
        else
          match d.legallyEffectiveFinality.time with
          | some final =>
            if concluded == final then
              fact notarialSource "Der Vertrag wurde innerhalb derselben Zeitmarke vor Scheidungsrechtskraft geschlossen"
                a.concludedBeforeFinalityWithinSameTick
            else .check "Abschluss und Scheidungsrechtskraft sind eindeutig geordnet" (concluded < final)
          | none => gap notarialSource "Die festgestellte Scheidungsrechtskraft ist datiert"
    | .notFinalThrough marriage through evidence =>
      if marriage != c.marriage || c.assessedAt < through || through < concluded then
        gap notarialSource "Die verneinte Scheidungsrechtskraft ist dieser Ehe und dem gesamten Zeitraum bis zum Abschluss zugeordnet"
      else
        fact notarialSource "Die Scheidung war bis zu diesem konkreten Vertragsabschluss rechtlich noch nicht wirksam"
          (if evidence == .no then .unknown else evidence)
    | .unknown => gap notarialSource "Ob die Scheidung vor Abschluss dieser Vereinbarung bereits rechtskräftig war, ist offen"

def Agreement.formRequired (a : Agreement) (c : Context) (t : DivorceTiming) : Guard :=
  .all [a.scope c,t.agreementPrecedesFinality a c]

structure NotarialRecording where
  key : AgreementKey
  record : String
  recording : Event
  allSpecificDeclarationsNotariallyRecordedForThisAgreement : Evidence := .unknown
  deriving Repr

def NotarialRecording.covers (n : NotarialRecording) (a : Agreement) (c : Context) : Guard :=
  if n.key != a.key || n.record.isEmpty then gap notarialSource "Die tatsächlich beurkundeten Erklärungen gehören zu genau dieser Vereinbarung"
  else .all [a.scope c,
    (match a.concludedAt.time with
     | some date =>
       n.recording.byCutoff notarialSource "Die vollständige notarielle Form war spätestens bei diesem Vertragsabschluss vorhanden" date
     | none => gap notarialSource "Die Beurkundung ist zeitlich dem konkreten Abschluss zugeordnet"),
    fact notarialSource "Die einander entsprechenden Erklärungen genau dieser Vereinbarung wurden wirksam notariell beurkundet"
      n.allSpecificDeclarationsNotariallyRecordedForThisAgreement]

inductive CourtProcedure where
  | regularSettlement
  | divorce | annulment | maritalStatus
  | unrelated | unknown | disputed
  deriving BEq, Repr

def CourtProcedure.isMarital : CourtProcedure → Bool
  | .divorce | .annulment | .maritalStatus => true
  | _ => false

structure CourtRecord where
  key : AgreementKey
  proceeding : String
  court : String
  protocol : String
  kind : CourtProcedure
  recorded : Event
  properCourtAndProcedureForThisMatter : Evidence := .unknown
  actualJudicialSettlement : Evidence := .unknown
  fullyRecordedTheseSpecificContractDeclarations : Evidence := .unknown
  legallyAdequateZPOProtocol : Evidence := .unknown
  earlierRecordedDeclarationsLegallyUsedUnchangedAtConclusion : Evidence := .unknown
  deriving Repr

def CourtRecord.binds (p : CourtRecord) (a : Agreement) (c : Context) : Guard :=
  if p.key != a.key || p.proceeding.isEmpty || p.court.isEmpty || p.protocol.isEmpty then
    gap judicialSource "Prozessgericht, Akte, Niederschrift und Unterhaltsklausel sind konkret miteinander verbunden"
  else .all [a.scope c,
    fact judicialSource "Das bezeichnete Prozessgericht ist in diesem tatsächlichen Verfahren für den Rechtsakt zuständig"
      p.properCourtAndProcedureForThisMatter,
    match a.concludedAt.time,p.recorded.time with
    | some date,some recordedAt => .all [
      p.recorded.byCutoff judicialSource "Die Erklärung wurde vor dem Prozessgericht wirksam protokolliert" c.assessedAt,
      if recordedAt == date then .top
      else if recordedAt < date then
        fact judicialSource
          "Die früher vollständig aufgenommenen Erklärungen waren für genau diesen späteren Abschluss rechtlich wirksam und wurden unverändert verwendet"
          p.earlierRecordedDeclarationsLegallyUsedUnchangedAtConclusion
      else .check "Die erst nach dem bezeichneten alten Vertragsschluss aufgenommenen Erklärungen ersetzen die Form bei diesem Abschluss nicht" false]
    | _,_ => gap judicialSource "Zeitlich zugeordneter protokollierter Abschluss gerade dieser Vereinbarung"]

def CourtRecord.replaces (p : CourtRecord) (a : Agreement) (c : Context) : Guard := .all [p.binds a c,
  if p.kind == .regularSettlement then
    Form.courtSettlementSubstitution {
      judicialSettlement := p.actualJudicialSettlement,
      declarationsInProtocol := p.fullyRecordedTheseSpecificContractDeclarations,
      protocolMeetsZPO := p.legallyAdequateZPOProtocol }
  else if p.kind.isMarital then .all [
    fact judicialSource "Die vollständigen Erklärungen zu genau dieser nachehelichen Unterhaltsvereinbarung sind in der gerichtlichen Niederschrift aufgenommen"
      p.fullyRecordedTheseSpecificContractDeclarations,
    fact judicialSource "Das Protokoll in der Ehesache ist nach den entsprechend geltenden zivilprozessualen Vorschriften rechtlich ausreichend"
      p.legallyAdequateZPOProtocol]
  else match p.kind with
    | .unknown => gap judicialSource "Die konkrete Verfahrensart und Vergleichs- oder Ehesache ist eingeordnet"
    | .disputed => fact judicialSource "Die konkrete Einordnung dieses gerichtlichen Verfahrens ist streitig" .disputed
    | _ => .check "Das Verfahren ermöglicht diese Beurkundungsersetzung weder als gerichtlicher Vergleich noch als Ehesache" false]

structure FormReview where
  notarial : Option NotarialRecording := none
  courtProtocol : Option CourtRecord := none
  allApplicableFormRoutesAreCompletelyReviewed : Evidence := .unknown
  deriving Repr

def FormReview.proof (f : FormReview) (a : Agreement) (c : Context) : Guard :=
  let remaining := match f.allApplicableFormRoutesAreCompletelyReviewed with
    | .yes => .check "Die genau dieser Vereinbarung zugeordneten Formen sind vollständig geprüft" false
    | .disputed => fact notarialSource "Die Vollständigkeit der für diesen Vertrag geprüften Formen ist streitig" .disputed
    | _ => gap notarialSource "Eine weitere für diesen Vertrag taugliche Form ist nicht ausgeschlossen"
  .any ((f.notarial.toList.map (·.covers a c)) ++ (f.courtProtocol.toList.map (·.replaces a c)) ++ [remaining])

def FormReview.adequate (f : FormReview) (a : Agreement) (c : Context) (t : DivorceTiming) : Guard :=
  .all [a.scope c,.any [f.proof a c,.deny (t.agreementPrecedesFinality a c)]]

def FormReview.defective (f : FormReview) (a : Agreement) (c : Context) (t : DivorceTiming) : Guard :=
  .all [a.formRequired c t,.deny (f.proof a c)]

def Agreement.rules (a : Agreement) (c : Context) (t : DivorceTiming) (f : FormReview) : List (Branch String) :=
  let time := a.concludedAt.time
  let target := a.key.contract ++ " / " ++ a.key.portion
  [emit "post-divorce-the-spouses-may-agree-on-maintenance" target
    "Die beiden Ehegatten können den konkret bezeichneten Unterhalt für die Zeit nach der Scheidung vereinbaren."
    [agreementSource] (a.relates c) (some c.assessedAt),
  emit "pre-finality-post-divorce-agreement-needs-notarial-form" target
    "Für diesen vor Rechtskraft geschlossenen Vertrag ist die notarielle Form erforderlich."
    [notarialSource] (a.formRequired c t) time] ++
  f.courtProtocol.toList.map (fun document =>
    emit "post-divorce-agreement-equivalent-court-record" target
      "Die konkret zugeordnete gerichtliche Niederschrift ersetzt die notarielle Beurkundung."
      [judicialSource,judicial127a] (document.replaces a c) time) ++
  [emit "post-divorce-agreement-meets-the-scoped-form-requirement" target
    "Die für diese Vereinbarung nach § 1585c geprüfte Formfrage steht dem Vertrag nicht entgegen."
    [notarialSource,judicialSource] (f.adequate a c t) time,
  emit "post-divorce-agreement-void-for-statutory-form-defect" target
    "Die vor Rechtskraft geschlossene Vereinbarung ist wegen des festgestellten gesetzlichen Formmangels nichtig."
    [notarialSource,judicialSource,nullity125] (f.defective a c t) time]

end GermanLegalLean.BGB.PostDivorceAgreement
