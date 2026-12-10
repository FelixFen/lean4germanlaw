import GermanLegalLean.Statutes.BGB.AdultCareTermination

namespace GermanLegalLean.BGB.AdultCarePostTermination

open AdultCareAppointment
open AdultCareTermination
open AdultCareJudicialOversight (OfficeKey)
open AdultCareApprovalProcedure (CaseFile before)
open AdultCareDepositBlocking (verifiedAt verifiedEvent)
open AdultCareTransactionApprovals (fact gap report)
open KinshipAndParentage (Event)

abbrev temporaryAuthorityId := "bgb.1874.1.1.temporary-authority-until-knowledge"
abbrev thirdPartyBarId := "bgb.1874.1.2.no-reliance-by-informed-third-party"
abbrev urgentDutiesId := "bgb.1874.2.1.urgent-affairs-until-heir-can-act"

inductive Reading where
  | wholeCareEnds
  | includesDismissal
  deriving BEq, Repr

inductive EndEvent where
  | endOfCare (review : TerminationReview)
  | dismissal (review : SuccessorReview)
  deriving Repr

def EndEvent.care : EndEvent → CareReview
  | .endOfCare review => review.care
  | .dismissal review => review.termination.care

structure MatterKey where
  care : CareKey
  formerOffice : OfficeKey
  affair : String
  deriving BEq, Repr

structure Review where
  ending : EndEvent
  office : Scope.Facts
  area : Area
  affair : String
  actionAt : Tick
  wasIncumbentInThisCareUntilEnd : Evidence := .unknown
  matterFallsWithinAssignedArea : Evidence := .unknown
  deriving Repr

def Review.key (r : Review) : MatterKey :=
  ⟨r.ending.care.key,OfficeKey.of r.office,r.affair⟩

def Review.formerScope (r : Review) (source : String) : Guard :=
  let care := r.ending.care
  let office := r.office.order
  if !sameCase care.context office.context || care.court != office.court then
    gap source "Bestellung und Aufgabenzuweisung gehören zur bezeichneten Betreuung"
  else .all [care.identified source,
    .check "Der einzelne fortzuführende Vorgang ist genau bezeichnet" !r.affair.isEmpty,
    .check "Der Zeitpunkt des Vorgangs liegt spätestens beim Aktenstand" (r.actionAt ≤ care.context.asOf),
    r.office.active source,r.office.assignment r.area source,
    fact source "Diese Person führte das konkrete Amt in diesem Betreuungsvorgang bis zum maßgeblichen Ende"
      r.wasIncumbentInThisCareUntilEnd,
    fact source "Die bezeichnete Angelegenheit fällt in den konkret zugewiesenen Aufgabenkreis"
      r.matterFallsWithinAssignedArea]

private def Review.afterCareEnd (r : Review) (t : TerminationReview) (source : String) : Guard :=
  let earlierThan (endProven : Guard) (when : Option Tick) : Guard :=
    if endProven.established then
      before source "Das frühere Amt ist für einen Zeitpunkt vor diesem erwiesenen Ende belegt"
        (some r.office.order.context.asOf) when
    else .top
  .all [t.endedBefore (some r.actionAt) source,
    earlierThan t.revocationRecorded t.revocationTime,
    earlierThan t.residentDeathRecorded t.residentDeathTime]

def Review.afterEnd (r : Review) (reading : Reading) (source : String) : Guard :=
  .all [r.formerScope source,
    match r.ending with
    | .endOfCare t => r.afterCareEnd t source
    | .dismissal d =>
      if reading == .wholeCareEnds then
        .check "Die bloße Entlassung fällt im Wortlautprofil nicht unter das Ende der Betreuung" false
      else if OfficeKey.of d.previousOffice != r.key.formerOffice then
        gap source "Die wirksame Entlassung betrifft genau das vorherige Amt"
      else
        let effective := d.dismissal.data?.bind (·.effectAt)
        .all [d.dismissed,
          .deny (d.termination.endedBefore effective source),
          before source "Das frühere Amt ist vor der wirksamen Entlassung belegt"
            (some r.office.order.context.asOf) effective,
          before source "Die geprüfte Angelegenheit liegt nach der wirksamen Entlassung"
            effective (some r.actionAt)]]

/-- A finding of first knowledge or first legally attributable knowledge, as distinct from a
    finding of absence through a documented point. Occurrence and absence use different warrants. -/
inductive Awareness where
  | firstAt (time : Tick) (onsetProved : Evidence)
  | absentThrough (time : Tick) (absenceProved : Evidence)
  | unknown
  | disputed
  deriving Repr

def Awareness.atTime (a : Awareness) (source label : String) (when availableAt : Tick) : Guard :=
  match a with
  | .firstAt t .yes =>
    if availableAt < t then gap source (label ++ " · Eintrittsbeleg erst nach Aktenstand")
    else if t == when then gap source (label ++ " · Reihenfolge an derselben Zeitmarke ist offen")
    else .check label (t < when)
  | .absentThrough t .yes =>
    if when ≤ t && t ≤ availableAt then .check label false
    else gap source (label ++ " · Der geprüfte Zeitraum ist nicht belegt")
  | .firstAt _ .disputed | .absentThrough _ .disputed | .disputed => fact source label .disputed
  | _ => gap source label

structure Knowledge where
  matter : MatterKey
  person : String
  actual : Awareness := .unknown
  legallyAttributable : Awareness := .unknown
  deriving Repr

def Knowledge.aware (k : Knowledge) (r : Review) (expected source : String) : Guard :=
  if k.matter != r.key || k.person != expected || expected.isEmpty then
    gap source "Kenntnisbefund ist der konkreten Person und Betreuungssache zugeordnet"
  else
    let cutoff := r.ending.care.context.asOf
    .any [k.actual.atTime source "Die konkret geprüfte Person kennt das Ende" r.actionAt cutoff,
      k.legallyAttributable.atTime source "Die konkret geprüfte Person muss das Ende rechtlich kennen" r.actionAt cutoff]

def Review.mayContinue (r : Review) (reading : Reading) (k : Knowledge) : Guard := .all [
  r.afterEnd reading temporaryAuthorityId,
  .deny (k.aware r r.office.order.holder temporaryAuthorityId)]

structure RecordedManagement where
  review : Review
  event : CaseEvent
  deriving Repr

def RecordedManagement.recorded (m : RecordedManagement) (source : String) : Guard :=
  let r := m.review
  let care := r.ending.care
  .all [(verifiedEvent m.event).forSubject care.context r.office.order.holder r.affair source
    "Die konkrete Besorgung durch den früheren Betreuer ist belegt" care.context.asOf,
    match verifiedAt m.event with
    | some t => .check "Die Vornahme der Angelegenheit hat die geprüfte Zeitmarke" (t == r.actionAt)
    | none => gap source "Die Vornahme der Angelegenheit ist zeitlich belegt"]

structure ThirdParty where
  management : RecordedManagement
  participant : String
  knowledge : Knowledge
  isPartyToTheRecordedTransaction : Evidence := .unknown
  deriving Repr

def ThirdParty.transaction (q : ThirdParty) : Guard :=
  let r := q.management.review
  .all [q.management.recorded thirdPartyBarId,
    .check "Ein vom ehemaligen Betreuer und betreuter Person verschiedener Dritter ist bezeichnet"
      (!q.participant.isEmpty && q.participant != r.office.order.holder &&
        q.participant != r.ending.care.context.person),
    fact thirdPartyBarId "Der Dritte ist genau an diesem belegten Rechtsgeschäft beteiligt"
      q.isPartyToTheRecordedTransaction]

def ThirdParty.relianceBar (q : ThirdParty) (reading : Reading) : Guard :=
  let r := q.management.review
  .all [r.afterEnd reading thirdPartyBarId,q.transaction,
    q.knowledge.aware r q.participant thirdPartyBarId]

def ThirdParty.relianceSupported (q : ThirdParty) (reading : Reading) (k : Knowledge) : Guard :=
  .all [q.management.review.mayContinue reading k,q.transaction,
    .deny (q.knowledge.aware q.management.review q.participant thirdPartyBarId)]

structure UrgencyReview where
  matter : MatterKey
  checkedAt : Tick
  affairsCannotWait : Evidence := .unknown
  heirCanManageThisAffair : Evidence := .unknown
  deriving Repr

def Review.mustHandleUrgent (r : Review) (u : UrgencyReview) : Guard :=
  if u.matter != r.key || u.checkedAt != r.actionAt then
    gap urgentDutiesId "Aufschub und Handlungsfähigkeit des Erben sind genau für diese Angelegenheit und diesen Zeitpunkt geprüft"
  else .all [r.afterEnd .wholeCareEnds urgentDutiesId,
    match r.ending with
    | .endOfCare t => t.byDeath
    | .dismissal _ => .bottom,
    fact urgentDutiesId "Die konkret zugewiesene Angelegenheit duldet keinen Aufschub" u.affairsCannotWait,
    .deny (fact urgentDutiesId "Der Erbe kann diese Angelegenheit bereits selbst besorgen" u.heirCanManageThisAffair)]

def Review.authorityFinding (r : Review) (reading : Reading) (k : Knowledge) : Branch String :=
  report "adult-care-post-termination" r.affair "temporary-authority" [temporaryAuthorityId]
    "Für diese Angelegenheit im übertragenen Aufgabenkreis besteht die befristete Fortführungsbefugnis aus § 1874 Absatz 1 Satz 1."
    (r.mayContinue reading k) (some r.actionAt)

def ThirdParty.findings (q : ThirdParty) (reading : Reading) (k : Knowledge) : List (Branch String) :=
  let r := q.management.review
  let emit := report "adult-care-post-termination" (r.affair ++ " · " ++ q.participant)
  [emit "informed-party-barred" [thirdPartyBarId]
    "Der Dritte kann sich bei genau diesem Geschäft wegen seiner Kenntnis oder seines Kennenmüssens nicht auf die Fortführungsbefugnis berufen."
    (q.relianceBar reading) (some r.actionAt),
  emit "no-knowledge-bar-for-this-party" [temporaryAuthorityId,thirdPartyBarId]
    "Eine Fortführungsbefugnis besteht. Für diesen Dritten ist die Wissensschranke des § 1874 Absatz 1 Satz 2 bei demselben Geschäft ausgeschlossen."
    (q.relianceSupported reading k) (some r.actionAt)]

def Review.urgencyFinding (r : Review) (u : UrgencyReview) : Branch String :=
  report "adult-care-post-termination" r.affair "urgent-duty-after-death" [urgentDutiesId]
    "Die bezeichnete unaufschiebbare Angelegenheit ist nach dem Ende durch Tod im bisherigen Aufgabenkreis zu besorgen, solange der Erbe dies noch nicht kann."
    (r.mustHandleUrgent u) (some r.actionAt)

namespace Examples

private def ctx : CaseRef := ⟨"XVII 882", "Helena Sauer", 165⟩
private def court := "Betreuungsgericht Rosenhain"
private def holder := "Nina Imai"
private def area : Area := .ordinary "Haushaltszahlungen"
private def care : CareReview := ⟨ctx,court,"Betreuung Z121",.yes⟩

private def event (name actor recipient subject : String) (when : Tick) : CaseEvent :=
  ⟨ctx.docket,ctx.person,name,actor,recipient,subject,Event.known when,.yes⟩

private def office : Scope.Facts :=
  let c := {ctx with asOf := 48}
  let reference := "Bestellung E811"
  let order : CourtOrder := {
    context := c
    court
    reference
    holder
    issued := event "E11" court "Gerichtsakte" reference 6
    appointsThisHolderInThisCase := .yes
    notice := .ordinary (event "B21" court holder reference 10) }
  ⟨order,[⟨area,.yes,.no⟩],.yes,.ordinary ⟨{c with asOf := 6},court,reference,"E11",some 69,.yes⟩,.yes⟩

private def disposition (id : String) (kind : DispositionKind) (effectiveAt : Tick) : JudicialChange :=
  ⟨care.key,OfficeKey.of office,id,kind,event ("E " ++ id) court "Gerichtsakte" id 25,
    .immediate .yes .yes .no
      (.affectedPerson (event ("Mitteilung " ++ id) court ctx.person id effectiveAt)),.yes,.yes⟩

private def noEnd : TerminationReview := ⟨care,.absentAfterReview,.absentAfterReview⟩
private def revoked : TerminationReview :=
  {noEnd with courtAction := .documented (disposition "A21" .endsCare 80) .yes}
private def died : TerminationReview :=
  let entry : RecordedDeath := ⟨care.key,ctx.person,"Standesamt Rosenhain",Event.known 82,
    event "Sterbenachweis S88" "Standesamt Rosenhain" "Gerichtsakte" ctx.person 108,.yes⟩
  {noEnd with deathOfResident := .documented entry .yes}
private def dismissal : SuccessorReview :=
  ⟨noEnd,office,area,.yes,.yes,
    .documented (disposition "E28" (.dismisses (OfficeKey.of office)) 84) .yes,.absentAfterReview,.unknown⟩

private def billing : Review := ⟨.endOfCare revoked,office,area,"Lieferrechnung R31",89,.yes,.yes⟩
private def billAfterDeath : Review := {billing with ending := .endOfCare died}
private def billAfterDismissal : Review := {billing with ending := .dismissal dismissal}
private def holderKnowledge (r : Review) : Knowledge := ⟨r.key,holder,.firstAt 98 .yes,.firstAt 94 .yes⟩
private def supplier := "Lieferdienst Traub"
private def purchase (r : Review) (a : Awareness) (due : Awareness := .absentThrough 91 .yes) : ThirdParty :=
  ⟨⟨r,event "Zahlungsabrede N72" holder supplier r.affair r.actionAt⟩,supplier,⟨r.key,supplier,a,due⟩,.yes⟩
private def emergency (r : Review) (canAct : Evidence := .no) : UrgencyReview :=
  ⟨r.key,r.actionAt,.yes,canAct⟩

private def no (g : Guard) : Bool := g.established false
private def opened (g : Guard) : Bool := !g.established && !g.established false

theorem a_former_caregiver_has_continuation_authority_only_before_actual_or_attributable_knowledge :
    let later := {billing with actionAt := 95}
    let beforeRevocation := {billing with actionAt := 79}
    let sameTime := {billing with actionAt := 80}
    let knowledgeAtSameTime := {billing with actionAt := 94}
    let ignoranceUnproved := {holderKnowledge billing with actual := .unknown}
    let privatePurpose := {billing with matterFallsWithinAssignedArea := .no}
    let earlierEnd := {billing with ending := .endOfCare {
      revoked with courtAction := .documented (disposition "A20" .endsCare 40) .yes }}
    (billing.mayContinue .wholeCareEnds (holderKnowledge billing)).established ∧
    no (later.mayContinue .wholeCareEnds (holderKnowledge later)) ∧
    no (beforeRevocation.mayContinue .wholeCareEnds (holderKnowledge beforeRevocation)) ∧
    opened (sameTime.mayContinue .wholeCareEnds (holderKnowledge sameTime)) ∧
    opened (knowledgeAtSameTime.mayContinue .wholeCareEnds (holderKnowledge knowledgeAtSameTime)) ∧
    opened (billing.mayContinue .wholeCareEnds ignoranceUnproved) ∧
    no (privatePurpose.mayContinue .wholeCareEnds (holderKnowledge privatePurpose)) ∧
    no (earlierEnd.mayContinue .wholeCareEnds (holderKnowledge earlierEnd)) := by decide

theorem separate_profiles_differ_for_the_same_proven_dismissal :
    no (billAfterDismissal.mayContinue .wholeCareEnds (holderKnowledge billAfterDismissal)) ∧
    (billAfterDismissal.mayContinue .includesDismissal (holderKnowledge billAfterDismissal)).established ∧
    no (billAfterDismissal.mustHandleUrgent (emergency billAfterDismissal)) := by decide

theorem knowledge_can_bar_one_participant_without_ending_the_former_caregivers_power :
    let q := purchase billing (.firstAt 87 .yes)
    let ignoredNotice := purchase billing (.absentThrough 90 .yes) (.firstAt 88 .yes)
    let stranger := {q with knowledge := {q.knowledge with person := "Fremde Person"}}
    let withoutKnowledge := purchase billing (.absentThrough 90 .yes)
    let notProven := purchase billing (.absentThrough 87 .yes)
    let invented := {q with management := {q.management with event := {q.management.event with event := Event.known 159}}}
    (billing.mayContinue .wholeCareEnds (holderKnowledge billing)).established ∧
    (q.relianceBar .wholeCareEnds).established ∧
    (ignoredNotice.relianceBar .wholeCareEnds).established ∧
    no (q.relianceSupported .wholeCareEnds (holderKnowledge billing)) ∧
    opened (stranger.relianceBar .wholeCareEnds) ∧
    no (withoutKnowledge.relianceBar .wholeCareEnds) ∧
    (withoutKnowledge.relianceSupported .wholeCareEnds (holderKnowledge billing)).established ∧
    opened (notProven.relianceBar .wholeCareEnds) ∧
    no (invented.relianceBar .wholeCareEnds) := by decide

theorem urgent_care_after_death_does_not_require_ignorance_and_ceases_with_the_heirs_capacity :
    let r := {billAfterDeath with actionAt := 100}
    let earlierRevocation := {r with ending := .endOfCare {died with courtAction := revoked.courtAction}}
    (r.mustHandleUrgent (emergency r)).established ∧
    no (r.mayContinue .wholeCareEnds (holderKnowledge r)) ∧
    no (r.mustHandleUrgent (emergency r .yes)) ∧
    opened (r.mustHandleUrgent (emergency r .unknown)) ∧
    no (r.mustHandleUrgent {emergency r with affairsCannotWait := .no}) ∧
    opened (r.mustHandleUrgent {emergency r with checkedAt := 99}) ∧
    no (billing.mustHandleUrgent (emergency billing)) ∧
    no (earlierRevocation.mustHandleUrgent (emergency earlierRevocation)) := by decide

private def row (id description : String) (r : Review) (reading : Reading) (knowledge : Knowledge)
    (q : Option ThirdParty := none) (u : Option UrgencyReview := none) : PackageCase :=
  let label := match reading with
    | .wholeCareEnds => "Wortlautprofil nach § 1870"
    | .includesDismissal => "Profil nach BT-Drs. 19/24445 S. 311"
  ⟨"FORTFUEHRUNG-" ++ id,description ++ " · " ++ label,
    [r.authorityFinding reading knowledge] ++ (q.toList.flatMap (·.findings reading knowledge)) ++
      (u.toList.map r.urgencyFinding),some r.ending.care.context.asOf,[],
    ["Vorgang bei Zeitmarke " ++ toString r.actionAt]⟩

def cases : List PackageCase :=
  let later := {billing with actionAt := 95}
  let sameTime := {billing with actionAt := 80}
  let knowledgeAtSameTime := {billing with actionAt := 94}
  let outside := {billing with matterFallsWithinAssignedArea := .no}
  let urgent := {billAfterDeath with actionAt := 100}
  let earlyRevocation := {urgent with ending := .endOfCare {died with courtAction := revoked.courtAction}}
  [
    row "UNAWARE-AT-ACT" "Nach sofort wirksamer Aufhebung liegen Kenntnis und Kennenmüssen erst beim späteren Aktennachweis vor" billing .wholeCareEnds (holderKnowledge billing),
    row "SHOULD-KNOW-BEFORE-ACT" "Bei der Handlung bestand bereits Kennenmüssen. Die tatsächliche Kenntnis folgt später" later .wholeCareEnds (holderKnowledge later),
    row "SAME-TIME-ORDER-OPEN" "Aufhebung und Handlung tragen dieselbe Zeitmarke. Ihre Reihenfolge ist nicht belegt" sameTime .wholeCareEnds (holderKnowledge sameTime),
    row "SAME-TIME-KNOWLEDGE-OPEN" "Beginn des Kennenmüssens und Handlung liegen an derselben Zeitmarke. Ihre Reihenfolge ist nicht belegt" knowledgeAtSameTime .wholeCareEnds (holderKnowledge knowledgeAtSameTime),
    row "HOLDER-KNOWLEDGE-UNCONFIRMED" "Ob die frühere Betreuerin das Ende bei der Handlung tatsächlich kannte, ist ungeklärt" billing .wholeCareEnds {holderKnowledge billing with actual := .unknown},
    row "UNASSIGNED-AFFAIR" "Die konkret geprüfte Angelegenheit gehörte bereits früher nicht zum Aufgabenkreis" outside .wholeCareEnds (holderKnowledge outside),
    row "ONLY-DISMISSAL-WORDING" "Die Betreuerin wird wirksam entlassen. Die Betreuung selbst besteht fort" billAfterDismissal .wholeCareEnds (holderKnowledge billAfterDismissal) none (some (emergency billAfterDismissal)),
    row "ONLY-DISMISSAL-MATERIALS" "Die Betreuerin wird wirksam entlassen. Die Betreuung selbst besteht fort" billAfterDismissal .includesDismissal (holderKnowledge billAfterDismissal) none (some (emergency billAfterDismissal)),
    row "INFORMED-THIRD-PARTY" "Der mitwirkende Lieferdienst kennt die Aufhebung bereits bei dem genau bezeichneten Geschäft" billing .wholeCareEnds (holderKnowledge billing) (some (purchase billing (.firstAt 87 .yes))),
    row "THIRD-PARTY-MUST-KNOW" "Der Lieferdienst kennt das Ende nicht, muss es aber bei diesem Geschäft kennen" billing .wholeCareEnds (holderKnowledge billing) (some (purchase billing .unknown (.firstAt 88 .yes))),
    row "THIRD-PARTY-ABSENCE-PROVED" "Beim zugeordneten Geschäft fehlten auch beim Lieferdienst Kenntnis und Kennenmüssen nachweislich" billing .wholeCareEnds (holderKnowledge billing) (some (purchase billing (.absentThrough 91 .yes))),
    row "THIRD-PARTY-ABSENCE-OUTDATED" "Die fehlende tatsächliche Kenntnis des Lieferdienstes ist nur bis vor dem Geschäft belegt" billing .wholeCareEnds (holderKnowledge billing) (some (purchase billing (.absentThrough 87 .yes))),
    row "DEATH-URGENT-HEIR-UNABLE" "Trotz Kenntnis des Todes ist eine Angelegenheit unaufschiebbar. Der Erbe kann diese noch nicht erledigen" urgent .wholeCareEnds (holderKnowledge urgent) none (some (emergency urgent)),
    row "DEATH-HEIR-ABLE" "Nach dem Tod kann der Erbe die konkrete Angelegenheit bereits erledigen" urgent .wholeCareEnds (holderKnowledge urgent) none (some (emergency urgent .yes)),
    row "DEATH-HEIR-ABILITY-OPEN" "Nach dem Tod ist die Fähigkeit des Erben für die konkrete Angelegenheit offen" urgent .wholeCareEnds (holderKnowledge urgent) none (some (emergency urgent .unknown)),
    row "DEATH-DEFERRABLE-AFFAIR" "Die nach dem Tod geprüfte Angelegenheit duldet Aufschub" urgent .wholeCareEnds (holderKnowledge urgent) none (some {emergency urgent with affairsCannotWait := .no}),
    row "DEATH-ONLY-AFTER-CARE-ENDED" "Die gerichtliche Aufhebung wurde schon vor dem späteren Tod wirksam" earlyRevocation .wholeCareEnds (holderKnowledge earlyRevocation) none (some (emergency earlyRevocation))
  ]

end Examples

def package : Package := ⟨"adult-care-post-termination","Fortführung von Angelegenheiten nach § 1874 BGB",Examples.cases⟩

end GermanLegalLean.BGB.AdultCarePostTermination
