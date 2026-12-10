import GermanLegalLean.Statutes.BGB.FamilySupport

namespace GermanLegalLean.BGB.SeparatedDwelling

open FamilySupport
open MarriageImpediments (Key)
open KinshipAndParentage (Event)

abbrev hardshipUseSource := "bgb.1361b.1.1.exclusive-use-needed-to-avoid-unfair-hardship"
abbrev childWelfareSource := "bgb.1361b.1.2.impairment-of-child-welfare-may-be-hardship"
abbrev propertyConsiderationSource := "bgb.1361b.1.3.special-consideration-of-property-leasehold-or-usufruct"
abbrev dwellingRightConsiderationSource := "bgb.1361b.1.3.special-consideration-of-other-proprietary-dwelling-rights"
abbrev wholeAfterViolenceSource := "bgb.1361b.2.1.whole-dwelling-regularly-awarded-after-injury-or-threat"
abbrev noFutureInjurySource := "bgb.1361b.2.2.exclusion-where-no-further-injury-or-threat-is-anticipated"
abbrev severeExceptionSource := "bgb.1361b.2.2.severity-restores-claim-despite-no-further-threat"
abbrev abstainSource := "bgb.1361b.3.1.duty-to-avoid-interference-with-use"
abbrev compensationSource := "bgb.1361b.3.2.equitable-compensation-for-use"
abbrev relocationSource := "bgb.1361b.4.1.irrebuttable-presumption-after-six-months-without-serious-return-intent"

inductive Area where
  | whole | part (extent : String)
  deriving BEq, Repr

def Area.named : Area → Bool
  | .whole => true
  | .part extent => !extent.isEmpty

structure DwellingRef where
  marriage : Key
  home : String
  parcel : String
  legallyTheMaritalHome : Evidence := .unknown
  deriving Repr

def DwellingRef.bound (d : DwellingRef) (c : Couple) (source : String) : Guard := .all [
  c.bound source,
  .check "Konkrete Ehewohnung und Grundstück sind dieser Ehe zugeordnet"
    (d.marriage == c.marriage && !d.home.isEmpty && !d.parcel.isEmpty),
  fact source "Die bezeichnete Wohnung ist die mit diesem Rechtsvorgang verbundene Ehewohnung" d.legallyTheMaritalHome]

structure DwellingClaim where
  dwelling : DwellingRef
  request : String
  applicant : String
  respondingSpouse : String
  atTime : Tick
  area : Area
  aSpouseLegallyWantsToLiveApart : Evidence := .unknown
  deriving Repr

def DwellingClaim.scope (f : DwellingClaim) (c : Couple) (source : String) : Guard := .all [
  f.dwelling.bound c source,c.between f.applicant f.respondingSpouse source,
  .check "Bezeichnetes Wohnungsbegehren betrifft konkrete Ehegatten, einen bestimmten Umfang und maßgeblichen Stichtag"
    (f.atTime == c.atTime && !f.request.isEmpty && f.area.named),
  .any [fact source "Die Ehegatten leben rechtlich getrennt" c.liveApart,
    fact source "Ein Ehegatte will im rechtlich einschlägigen Sinn getrennt leben" f.aSpouseLegallyWantsToLiveApart]]

structure ChildWelfareFinding where
  marriage : Key
  home : String
  request : String
  child : String
  atTime : Tick
  childLivesInHousehold : Evidence := .unknown
  welfareImpaired : Evidence := .unknown
  impairmentSupportsUnfairHardship : Evidence := .unknown
  deriving Repr

def ChildWelfareFinding.relevant (a : ChildWelfareFinding) (f : DwellingClaim) (c : Couple) : Guard :=
  let source := childWelfareSource
  .all [f.scope c source,
    .check "Belastung des Kindes betrifft dieselbe Wohnung und dasselbe Verfahren im maßgeblichen Zeitraum"
      (a.marriage == f.dwelling.marriage && a.home == f.dwelling.home && a.request == f.request &&
        a.atTime == f.atTime && !a.child.isEmpty && !c.marriage.contains a.child),
    fact source "Das konkret betroffene Kind lebt im Haushalt" a.childLivesInHousehold,
    fact source "Sein Wohl ist durch die einschlägigen Umstände beeinträchtigt" a.welfareImpaired]

def ChildWelfareFinding.hardship (a : ChildWelfareFinding) (f : DwellingClaim) (c : Couple) : Guard :=
  .all [a.relevant f c,
    fact childWelfareSource "Die festgestellte Kindeswohlbeeinträchtigung trägt die Einordnung als unbillige Härte im geprüften Umfang"
      a.impairmentSupportsUnfairHardship]

def ChildWelfareFinding.rule (a : ChildWelfareFinding) (f : DwellingClaim) (c : Couple) : Branch String :=
  emit "child-welfare-can-constitute-unfair-dwelling-hardship" a.child
    "Die festgestellte Beeinträchtigung des Wohls dieses im Haushalt lebenden Kindes kann die unbillige Härte für die Wohnungsentscheidung begründen."
    [childWelfareSource] (a.relevant f c) (some f.atTime)

inductive ChildHardship where
  | assessed (finding : ChildWelfareFinding)
  | noRelevantImpairment (confirmed : Evidence)
  | unknown | disputed
  deriving Repr

structure HardshipReview where
  matter : DwellingClaim
  unfairHardshipOnOtherGrounds : Evidence := .unknown
  childWelfare : ChildHardship := .unknown
  necessaryAfterBalancingRespondentsInterests : Evidence := .unknown
  deriving Repr

def HardshipReview.proven (f : HardshipReview) (c : Couple) : Guard :=
  let source := hardshipUseSource
  let throughChild := match f.childWelfare with
    | .assessed child => child.hardship f.matter c
    | .noRelevantImpairment .yes => fact childWelfareSource "Einschlägige Kindeswohlbeeinträchtigungen sind im geprüften Umfang gegeben" .no
    | .noRelevantImpairment .disputed | .disputed => fact childWelfareSource "Einschlägige Kindeswohlbeeinträchtigungen sind streitig" .disputed
    | .noRelevantImpairment _ | .unknown => gap childWelfareSource "Eine unbillige Härte durch Kindeswohlbeeinträchtigung wurde rechtlich eingeordnet"
  .all [f.matter.scope c source,
    .any [fact source "Die unbillige Härte im konkret geprüften Umfang besteht aus anderen rechtlich festgestellten Umständen"
      f.unfairHardshipOnOtherGrounds,throughChild],
    fact source "Gerade die begehrte alleinige Benutzung ist auch unter Berücksichtigung der Gegenseite zur Vermeidung dieser Härte notwendig"
      f.necessaryAfterBalancingRespondentsInterests]

def HardshipReview.rule (f : HardshipReview) (c : Couple) : Branch String :=
  emit "claim-to-exclusive-use-within-necessary-scope-to-avoid-hardship" f.matter.request
    "Der Ehegatte kann die Wohnung im geprüften notwendigen Umfang zur alleinigen Benutzung verlangen."
    [hardshipUseSource] (f.proven c) (some f.matter.atTime)

inductive TitleKind where
  | ownership | hereditaryBuildingRight | usufruct | condominium | permanentOccupancy | proprietaryResidence
  deriving Repr

def TitleKind.source : TitleKind → String
  | .ownership | .hereditaryBuildingRight | .usufruct => propertyConsiderationSource
  | .condominium | .permanentOccupancy | .proprietaryResidence => dwellingRightConsiderationSource

inductive Holding where
  | alone | withThirdParty (other : String) | withOtherSpouse | unknown | disputed
  deriving Repr

structure DwellingTitle where
  marriage : Key
  home : String
  parcel : String
  holder : String
  kind : TitleKind
  holding : Holding
  atTime : Tick
  rightLegallyHeld : Evidence := .unknown
  deriving Repr

def DwellingTitle.specialRegardIsDue (a : DwellingTitle) (f : DwellingClaim) (c : Couple) : Guard :=
  let source := a.kind.source
  .all [f.scope c source,
    .check "Dingliches Recht betrifft dieselbe Wohnung, dasselbe Grundstück und einen der Ehegatten"
      (a.marriage == f.dwelling.marriage && a.home == f.dwelling.home && a.parcel == f.dwelling.parcel &&
        c.marriage.contains a.holder && a.atTime == f.atTime),
    fact source "Das konkret bezeichnete dingliche Recht steht diesem Ehegatten rechtlich zu" a.rightLegallyHeld,
    match a.holding with
    | .alone => .top
    | .withThirdParty p => .check "Der Mitberechtigte ist eine konkret benannte dritte Person" (!p.isEmpty && !c.marriage.contains p)
    | .withOtherSpouse => .bottom
    | .unknown => gap source "Alleinige oder mit einer dritten Person geteilte Berechtigung ist geklärt"
    | .disputed => fact source "Die Inhaberschaft des dinglichen Rechts ist streitig" .disputed]

def DwellingTitle.rule (a : DwellingTitle) (f : DwellingClaim) (c : Couple) : Branch String :=
  emit "property-title-of-spouse-given-special-weight" a.holder
    "Das an der konkreten Wohnung oder ihrem Grundstück bestehende dingliche Recht ist bei der Härteentscheidung besonders zu berücksichtigen."
    [a.kind.source] (a.specialRegardIsDue f c) (some f.atTime)

inductive InjuryInterest where
  | body | health | freedom | sexualAutonomy
  deriving Repr

inductive ThreatInterest where
  | injury (kind : InjuryInterest) | life
  deriving Repr

inductive WrongfulAct where
  | injury (kind : InjuryInterest) (unlawful intentional : Evidence)
  | threat (kind : ThreatInterest) (unlawful : Evidence)
  | outside | unknown | disputed
  deriving Repr

def WrongfulAct.qualifies : WrongfulAct → Guard
  | .injury _ unlawful intentional => .all [
    fact wholeAfterViolenceSource "Die Verletzung des gesetzlich bezeichneten Rechtsguts war widerrechtlich" unlawful,
    fact wholeAfterViolenceSource "Der beklagte Ehegatte handelte vorsätzlich" intentional]
  | .threat _ unlawful =>
    fact wholeAfterViolenceSource "Die Drohung mit Verletzung eines gesetzlich bezeichneten Rechtsguts oder des Lebens war widerrechtlich"
      unlawful
  | .outside => .bottom
  | .unknown => gap wholeAfterViolenceSource "Der konkrete Tatbestand der Verletzung oder Drohung ist festgestellt"
  | .disputed => fact wholeAfterViolenceSource "Die Zuordnung der Verletzung oder Drohung ist streitig" .disputed

structure ViolenceReview where
  caseId : DwellingClaim
  act : String
  actor : String
  victim : String
  occurred : Event
  kind : WrongfulAct
  moreViolationsOrThreatsAnticipated : Evidence := .unknown
  severityMakesCohabitationUnreasonable : Evidence := .unknown
  otherwiseNoDepartureFromWholeDwellingRule : Evidence := .unknown
  deriving Repr

def ViolenceReview.qualifyingAct (f : ViolenceReview) (c : Couple) : Guard :=
  let source := wholeAfterViolenceSource
  .all [f.caseId.scope c source,
    .check "Bezeichnete Tat betrifft die beiden Ehegatten in den gesetzlich bezeichneten Rollen"
      (f.actor == f.caseId.respondingSpouse && f.victim == f.caseId.applicant && !f.act.isEmpty),
    f.occurred.byCutoff source "Die bezeichnete Verletzung oder Drohung liegt bis zur Wohnungsprüfung vor" f.caseId.atTime,
    f.kind.qualifies]

def ViolenceReview.futureRisk (f : ViolenceReview) : Guard :=
  fact noFutureInjurySource "Bei diesem konkreten Vorgang sind weitere Verletzungen oder widerrechtliche Drohungen zu besorgen"
    f.moreViolationsOrThreatsAnticipated

def ViolenceReview.severe (f : ViolenceReview) : Guard :=
  fact severeExceptionSource "Wegen der Schwere dieser Tat ist der verletzten Person das weitere Zusammenleben nicht zuzumuten"
    f.severityMakesCohabitationUnreasonable

def ViolenceReview.removedClaim (f : ViolenceReview) (c : Couple) : Guard := .all [
  f.qualifyingAct c,.deny f.futureRisk,.deny f.severe]

def ViolenceReview.severityRetainsClaim (f : ViolenceReview) (c : Couple) : Guard := .all [
  f.qualifyingAct c,.deny f.futureRisk,f.severe]

def ViolenceReview.entitledToWhole (f : ViolenceReview) (c : Couple) : Guard := .all [
  f.qualifyingAct c,
  .check "Der geprüfte Antrag bezieht sich auf die gesamte Ehewohnung" (f.caseId.area == .whole),
  .any [f.futureRisk,f.severe],
  fact wholeAfterViolenceSource "Für die gesamte Wohnung greifen keine anderen rechtlich beurteilten besonderen Abweichungen vom Regelfall"
    f.otherwiseNoDepartureFromWholeDwellingRule]

def ViolenceReview.rules (f : ViolenceReview) (c : Couple) : List (Branch String) :=
  [emit "whole-dwelling-regularly-owed-after-qualifying-injury-or-threat" f.caseId.request
    "Wegen der einschlägigen Verletzung oder Drohung ist die gesamte Wohnung im gesetzlich geregelten Regelfall zur alleinigen Benutzung zu überlassen."
    [wholeAfterViolenceSource] (f.entitledToWhole c) (some f.caseId.atTime),
   emit "special-violence-claim-barred-if-no-risk-and-cohabitation-reasonable" f.caseId.request
    "Der besondere Anspruch nach Absatz 2 ist für diese Wohnungszuordnung wegen fehlender weiterer Gefahr und fehlender schwerer Unzumutbarkeit ausgeschlossen."
    [noFutureInjurySource] (f.removedClaim c) (some f.caseId.atTime),
   emit "severe-offense-keeps-claim-even-without-further-risk" f.caseId.request
    "Die Schwere der Tat lässt den Anspruch nach Absatz 2 trotz fehlender weiterer Gefahr bestehen."
    [severeExceptionSource] (f.severityRetainsClaim c) (some f.caseId.atTime)]

structure UseGrant where
  dwelling : DwellingRef
  grant : String
  area : Area
  beneficiary : String
  otherSpouse : String
  effective : Event
  legallyExistsAtReview : Evidence := .unknown
  deriving Repr

def UseGrant.bound (g : UseGrant) (c : Couple) (source : String) : Guard := .all [
  g.dwelling.bound c source,c.between g.beneficiary g.otherSpouse source,
  .check "Überlassung der konkreten Wohnung und ihres Umfangs ist bezeichnet" (!g.grant.isEmpty && g.area.named),
  g.effective.byCutoff source "Wohnung oder Wohnungsteil wurde zum alleinigen Gebrauch wirksam überlassen" c.atTime,
  fact source "Das wirksame Nutzungsrecht besteht für den geprüften Zeitraum fort" g.legallyExistsAtReview]

structure UseInterference where
  marriage : Key
  home : String
  grant : String
  conduct : String
  actor : String
  affectedArea : Area
  aptToImpedeOrPreventExerciseOfUse : Evidence := .unknown
  deriving Repr

def UseInterference.duty (a : UseInterference) (g : UseGrant) (c : Couple) : Guard :=
  let source := abstainSource
  .all [g.bound c source,
    .check "Verhalten des nicht nutzungsberechtigten Ehegatten betrifft unmittelbar dieselbe Gebrauchsüberlassung"
      (a.marriage == g.dwelling.marriage && a.home == g.dwelling.home && a.grant == g.grant &&
        a.actor == g.otherSpouse && a.affectedArea.named && !a.conduct.isEmpty),
    fact source "Das dieser Fläche zugeordnete Verhalten ist geeignet, gerade das bezeichnete Nutzungsrecht zu erschweren oder zu vereiteln"
      a.aptToImpedeOrPreventExerciseOfUse]

def UseInterference.rule (a : UseInterference) (g : UseGrant) (c : Couple) : Branch String :=
  emit "nonbeneficiary-must-abstain-from-interference-with-residential-use" a.conduct
    "Der andere Ehegatte muss das konkrete Verhalten unterlassen, weil es die beurteilte Ausübung des Nutzungsrechts erschweren oder vereiteln kann."
    [abstainSource] (a.duty g c) (some c.atTime)

structure UseCharge where
  marriage : Key
  home : String
  grant : String
  claimant : String
  liableBeneficiary : String
  feeExtent : String
  equitableForThisUse : Evidence := .unknown
  deriving Repr

def UseCharge.payable (a : UseCharge) (g : UseGrant) (c : Couple) : Guard :=
  let source := compensationSource
  .all [g.bound c source,
    .check "Der Vergütungsanspruch betrifft denselben überlassenen Wohnraum und genau die beteiligten Ehegatten"
      (a.marriage == g.dwelling.marriage && a.home == g.dwelling.home && a.grant == g.grant &&
        a.claimant == g.otherSpouse && a.liableBeneficiary == g.beneficiary && !a.feeExtent.isEmpty),
    fact source "Die konkret verlangte Vergütung für die Nutzung entspricht im bezeichneten Umfang der Billigkeit"
      a.equitableForThisUse]

def UseCharge.rule (a : UseCharge) (g : UseGrant) (c : Couple) : Branch String :=
  emit "use-beneficiary-owes-equitable-residential-use-compensation" a.feeExtent
    "Der andere Ehegatte kann vom Nutzungsberechtigten im geprüften billigen Umfang eine Vergütung für die Nutzung verlangen."
    [compensationSource] (a.payable g c) (some c.atTime)

structure ReturnNotice where
  marriage : Key
  home : String
  departure : String
  fromSpouse : String
  forSpouse : String
  noticed : Event
  seriouslyManifestedIntentToReturn : Evidence := .unknown
  deriving Repr

inductive ReturnHistory where
  | noneWithinDeadline (confirmed : Evidence)
  | known (notice : ReturnNotice) (noOtherTimelyNotice : Evidence)
  | unknown | disputed
  deriving Repr

structure Departure where
  dwelling : DwellingRef
  file : String
  departed : String
  remained : String
  separation : Event
  movedOut : Event
  remainingSpouseStayedInThisHome : Evidence := .unknown
  lastTimelyTick : Option Tick := none
  legalSixMonthEndFromDeparture : Evidence := .unknown
  intent : ReturnHistory
  deriving Repr

def Departure.noticeCovers (d : Departure) (n : ReturnNotice) (endTime : Tick) : Guard :=
  let source := relocationSource
  if n.marriage == d.dwelling.marriage && n.home == d.dwelling.home && n.departure == d.file &&
      n.fromSpouse == d.departed then
    if n.forSpouse.isEmpty then gap source "Der rechtliche Empfänger der zugeordneten Rückkehrbekundung ist bekannt"
    else if n.forSpouse != d.remained then
      fact source "Die Rückkehrabsicht wurde rechtlich gegenüber dem in der Ehewohnung verbliebenen Ehegatten bekundet" .no
    else .all [n.noticed.byCutoff source "Eine Rückkehrabsicht wurde gegenüber dem in der Wohnung verbliebenen Ehegatten bis zum Fristende bekundet" endTime,
        fact source "Die bekundete Absicht der Rückkehr in diese Ehewohnung ist ernstlich" n.seriouslyManifestedIntentToReturn,
        match d.movedOut.time,n.noticed.time with
        | some moved,some notice =>
          if moved == notice then gap source "Trotz gleicher Zeitmarke ist festgestellt, ob die Rückkehrabsicht erst nach dem Auszug bekundet wurde"
          else .check "Bekundung der Rückkehrabsicht ist dem Auszug nachgeordnet" (moved < notice)
        | _,_ => gap source "Bekundung und Auszug sind zeitlich verbunden"]
  else gap source "Bekundung der Rückkehrabsicht gehört zu diesem Auszug und den bezeichneten Ehegatten"

def Departure.noTimelyIntent (d : Departure) (endTime : Tick) : Guard :=
  let source := relocationSource
  match d.intent with
  | .noneWithinDeadline .yes =>
    fact source "Für diesen Auszug ist keine fristgerechte ernstliche Rückkehrbekundung erfolgt" .yes
  | .noneWithinDeadline .disputed | .disputed =>
    fact source "Eine fristgerechte ernstliche Rückkehrbekundung ist streitig" .disputed
  | .noneWithinDeadline _ | .unknown =>
    gap source "Das Ausbleiben einer fristgerechten ernstlichen Rückkehrbekundung ist geprüft"
  | .known n complete =>
    let notice := d.noticeCovers n endTime
    if notice.established false then
      match complete with
      | .yes => .deny notice
      | .disputed => fact source "Weitere rechtzeitige ernstliche Rückkehrbekundungen sind streitig" .disputed
      | _ => gap source "Weitere fristgerechte ernstliche Rückkehrbekundungen sind geprüft"
    else .deny notice

def Departure.presumed (d : Departure) (c : Couple) : Guard :=
  let source := relocationSource
  .all [d.dwelling.bound c source,c.between d.departed d.remained source,
    .check "Der konkrete Auszug und die Fortdauer des Wohnens sind demselben Gegenstand zugeordnet" !d.file.isEmpty,
    fact source "Der andere Ehegatte ist in derselben Ehewohnung verblieben" d.remainingSpouseStayedInThisHome,
    d.separation.byCutoff source "Die rechtliche Trennung nach § 1567 Absatz 1 ist eingetreten" c.atTime,
    d.movedOut.byCutoff source "Der bezeichnete Ehegatte ist aus der Ehewohnung ausgezogen" c.atTime,
    match d.separation.time,d.movedOut.time with
    | some separated,some moved =>
      if separated == moved then gap source "Trotz gleicher Zeitmarke ist die Abfolge von Trennung und Auszug festgestellt"
      else .check "Der Auszug erfolgte nach der rechtlichen Trennung" (separated < moved)
    | _,_ => gap source "Die Reihenfolge von Getrenntleben und Auszug ist bestimmt",
    match d.movedOut.time,d.lastTimelyTick with
    | some moved,some ending => .all [
      fact source "Sechs Monate ab genau diesem Auszug sind im maßgeblichen rechtlichen Kalendersystem bestimmt"
        d.legalSixMonthEndFromDeparture,
      .check "Die sechsmonatige Frist ist am maßgeblichen Zeitpunkt bereits abgelaufen"
        (moved < ending && ending < c.atTime),
      d.noTimelyIntent ending]
    | _,_ => gap source "Auszug und rechtliches Fristende sind kalendarisch zugeordnet"]

def Departure.rule (d : Departure) (c : Couple) : Branch String :=
  emit "irrefutable-presumption-of-exclusive-use-for-remaining-spouse" d.dwelling.home
    s!"Es wird unwiderleglich vermutet, dass der ausgezogene Ehegatte {d.remained} das alleinige Nutzungsrecht überlassen hat."
    [relocationSource] (d.presumed c) (some c.atTime)

end GermanLegalLean.BGB.SeparatedDwelling
