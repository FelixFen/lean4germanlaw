import GermanLegalLean.Statutes.BGB.MarriedNames
import GermanLegalLean.Statutes.BGB.CaseEvidence
import GermanLegalLean.Statutes.BGB.PaidBusinessManagement

namespace GermanLegalLean.BGB.ChildNameBasis

open AdoptionStatusAndName (RecordedFamilyName)
open MarriedNames (fact gap wellFormedName)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

structure Family where
  child : String
  firstParent : String
  secondParent : Option String
  deriving BEq, Repr

def Family.containsParent (family : Family) (person : String) : Bool :=
  person == family.firstParent || family.secondParent == some person

def Family.parents (family : Family) : List String := family.firstParent :: family.secondParent.toList

structure ChildContext where
  family : Family
  birth : Occurrence
  assessedAt : Tick
  firstIsLegalParent : Evidence := .unknown
  secondIsLegalParent : Evidence := .unknown
  pinnedLawApplies : Evidence := .unknown
  deriving Repr

def ChildContext.scope (context : ChildContext) (source : String) : Guard := .all [
  .check "Kind, festgestellter Elternteil und Geburtsereignis sind bestimmt"
    (!context.family.child.isEmpty && context.family.parents.all (! ·.isEmpty) &&
      context.family.secondParent != some context.family.firstParent &&
      !context.family.containsParent context.family.child && !context.birth.name.isEmpty),
  context.birth.observed context.assessedAt "Tatsächliche Geburt des bezeichneten Kindes" [source],
  fact source "Der erste bezeichnete Elternteil hat für diese Namensfrage die rechtliche Elternstellung" context.firstIsLegalParent,
  fact source "Für diese konkrete Namensfrage gilt in sachlicher und zeitlicher Hinsicht die gepinnte BGB-Fassung"
    context.pinnedLawApplies]

def ChildContext.pair (context : ChildContext) (source : String) : Guard := .all [context.scope source,
  match context.family.secondParent with
  | some _ => fact source "Auch die zweite bezeichnete Person hat die rechtliche Elternstellung" context.secondIsLegalParent
  | none => if context.secondIsLegalParent == .no then .bottom
    else gap source "Festgestellter zweiter rechtlicher Elternteil dieses Kindes"]

def ChildContext.confirmedParent (context : ChildContext) (person source : String) : Guard :=
  if person == context.family.firstParent then context.scope source
  else if context.family.secondParent == some person then context.pair source
  else .bottom

structure CustodyReview where
  family : Family
  atTime : Tick
  firstParentHasCustody : Evidence := .unknown
  secondParentHasCustody : Evidence := .unknown
  deriving Repr

def CustodyReview.bound (record : CustodyReview) (context : ChildContext) (atTime : Tick) (source : String) : Guard :=
  if record.family != context.family || record.atTime != atTime then
    gap source "Elterliche Sorge für genau dieses Kind zum für die Namensfrage maßgeblichen Zeitpunkt"
  else .all [context.scope source,.check "Die Sorgebeurteilung liegt spätestens am Prüfstichtag" (atTime ≤ context.assessedAt)]

def CustodyReview.joint (record : CustodyReview) (context : ChildContext) (atTime : Tick) (source : String) : Guard :=
  .all [context.pair source,record.bound context atTime source,
    fact source "Der erste bezeichnete Elternteil hat zum Stichtag elterliche Sorge" record.firstParentHasCustody,
    fact source "Der zweite bezeichnete Elternteil hat zum Stichtag elterliche Sorge" record.secondParentHasCustody]

def CustodyReview.heldBy (record : CustodyReview) (context : ChildContext) (atTime : Tick) (person source : String) : Guard :=
  .all [record.bound context atTime source,
    if person == context.family.firstParent then fact source "Erster Elternteil ist sorgeberechtigt" record.firstParentHasCustody
    else if context.family.secondParent == some person then
      .all [context.pair source,fact source "Zweiter Elternteil ist sorgeberechtigt" record.secondParentHasCustody]
    else .bottom]

def CustodyReview.sole (record : CustodyReview) (context : ChildContext) (atTime : Tick) (person source : String) : Guard :=
  .all [record.heldBy context atTime person source,
    .deny (fact source "Der jeweils andere Elternteil ist ebenfalls sorgeberechtigt"
      (if person == context.family.firstParent then record.secondParentHasCustody else record.firstParentHasCustody))]

structure NameAt where
  person : String
  atTime : Tick
  registerRecord : String
  name : RecordedFamilyName
  actuallyLegallyCarried : Evidence := .unknown
  deriving Repr

def NameAt.matching (value : NameAt) (person : String) (atTime : Tick) (source : String) : Guard :=
  if value.person != person || value.atTime != atTime then
    gap source "Amtlich oder rechtlich belegter Familienname genau dieser Person am maßgeblichen Zeitpunkt"
  else .all [.check "Namensbeleg und Bestandteile sind bestimmt"
      (!value.registerRecord.isEmpty && wellFormedName value.name),
    fact source "Die Person führt rechtlich genau diesen belegten Familiennamen" value.actuallyLegallyCarried]

inductive ParentsCommonName where
  | qualified (first second : NameAt) (sameBindingMarriedName : Evidence)
  | noName (family : Family) (atTime : Tick) (allRelevantNamesReviewed : Evidence)
  | unknown | disputed
  deriving Repr

def ParentsCommonName.absence (file : ParentsCommonName) (context : ChildContext) (atTime : Tick) (source : String) : Guard :=
  match file with
  | .noName family reviewedAt checked =>
    if family != context.family || reviewedAt != atTime || atTime > context.assessedAt then
      gap source "Der Negativbeleg zum Ehenamen muss sich auf diese Eltern und den maßgeblichen Zeitpunkt beziehen"
    else fact source "Diese Eltern führen zum geprüften Zeitpunkt nach bestätigter Prüfung keinen Ehenamen"
      (if checked == .no then .unknown else checked)
  | .qualified first second binding =>
    let current := Guard.all [context.pair source,first.matching context.family.firstParent atTime source,
      if context.family.secondParent == some second.person then second.matching second.person atTime source
      else gap source "Namensbeleg genau des zweiten rechtlichen Elternteils"]
    if current.established && binding == .yes && first.name.display == second.name.display &&
        first.name.components == second.name.components then .deny current
    else if current.established && binding == .yes then
      fact source "Die belegten Namen widersprechen dem behaupteten gemeinsamen Ehenamen" .disputed
    else gap source "Ob ein Ehename für diese Eltern am maßgeblichen Zeitpunkt rechtlich feststeht"
  | .unknown => gap source "Ob die Eltern zum rechtlich maßgeblichen Zeitpunkt einen Ehenamen führen"
  | .disputed => fact source "Führung eines gemeinsamen Ehenamens ist streitig" .disputed

structure NameDeclaration where
  family : Family
  act : Occurrence
  makers : List String
  office : String
  received : Occurrence
  officeCompetentAndReceiptEffective : Evidence := .unknown
  publiclyAuthenticated : Option Form.Facts := none
  certificateIsForThisActAndAllMakers : Evidence := .unknown
  deriving Repr

def NameDeclaration.scope (statement : NameDeclaration) (context : ChildContext) (required : List String)
    (source : String) : Guard := .all [context.scope source,
  .check "Erklärung, beteiligte Personen, Kind und Standesamt sind konkret zugeordnet"
    (statement.family == context.family && !statement.act.name.isEmpty && !statement.received.name.isEmpty &&
      !statement.office.isEmpty && statement.makers.length == required.length &&
      statement.makers.length == statement.makers.eraseDups.length && statement.makers.all required.contains),
  statement.act.observed context.assessedAt "Abgabe genau dieser Erklärung" [source],
  statement.received.observed context.assessedAt "Zugang der konkret zugeordneten Erklärung beim Standesamt" [source],
  PaidBusinessManagement.chronology source [context.birth,statement.act,statement.received],
  .check "Der tatsächliche Zugang fällt nicht vor die Abgabe" (statement.act.atTime ≤ statement.received.atTime),
  fact source "Der Zugang beim bezeichneten Standesamt ist für diese Erklärung rechtlich maßgeblich"
    statement.officeCompetentAndReceiptEffective]

def NameDeclaration.authenticated (statement : NameDeclaration) (source : String) : Guard :=
  match statement.publiclyAuthenticated with
  | none => gap source "Öffentliche Beglaubigung der genau bezeichneten Erklärung"
  | some facts =>
    if statement.certificateIsForThisActAndAllMakers != .yes then
      fact source "Formbeleg ist dieser Erklärung und ihren Erklärenden zuzuordnen"
        (if statement.certificateIsForThisActAndAllMakers == .disputed then .disputed else .unknown)
    else .all [.check "Formbeleg erfasst die festgestellte Anzahl Erklärender"
      (facts.declarations.isContract == (statement.makers.length == 2)),Form.authenticationForm facts]

structure BirthRecording where
  family : Family
  observationAt : Tick
  record : Datum (Option Occurrence)
  statementAfterRecordAtSharedTick : Evidence := .unknown
  deriving Repr

def BirthRecording.declaredAfter (record : BirthRecording) (statement : NameDeclaration) (context : ChildContext)
    (source : String) : Guard :=
  if record.family != context.family || record.observationAt != context.assessedAt then
    gap source "Beurkundung der Geburt dieses Kindes zum relevanten Prüfzeitpunkt"
  else record.record.checked "Zeitlich zugeordnete Beurkundung dieser Geburt" [source] fun
    | none => .bottom
    | some entry => .all [
      .check "Die Beurkundung dieses Kindes ist bezeichnet" !entry.name.isEmpty,
      entry.observed record.observationAt "Tatsächlich erfolgte Beurkundung der Geburt" [source],
      PaidBusinessManagement.chronology source [context.birth,entry,statement.act],
      PaidBusinessManagement.ordered source "Erklärung wurde nach der Beurkundung abgegeben"
        entry statement.act record.statementAfterRecordAtSharedTick]

def BirthRecording.formWhenNeeded (record : BirthRecording) (statement : NameDeclaration) (context : ChildContext)
    (source : String) : Guard :=
  .any [statement.authenticated source,.deny (record.declaredAfter statement context source)]

structure ChildParticipation where
  family : Family
  forFiling : String
  atTime : Tick
  action : Option NameDeclaration
  completedYearsDetermined : Datum Nat
  limitedTransactionalCapacity : Evidence := .unknown
  assentByLegalRepresentative : Evidence := .unknown
  actualChildConsentOrJoinder : Evidence := .unknown
  completedYearsAtChildAct : Datum Nat := .unknown
  deriving Repr

def ChildParticipation.bound (participation : ChildParticipation) (matter : Occurrence)
    (context : ChildContext) (source : String) : Guard :=
  if participation.family != context.family || participation.forFiling != matter.name ||
      participation.atTime != matter.atTime then
    gap source "Alters- und Mitwirkungsbelege genau für dieses Kind und diese Namensbestimmung"
  else .top

def ChildParticipation.requireFromFiveForEvent (participation : ChildParticipation) (matter : Occurrence)
    (context : ChildContext) (registryFormAlsoRequired : Bool) (source : String) : Guard := .all [
  participation.bound matter context source,
  participation.completedYearsDetermined.checked "Rechtlich ermitteltes vollendetes Lebensalter des Kindes" [source] fun age =>
    if age < 5 then .check "Das Kind hat das fünfte Lebensjahr noch nicht vollendet" true
    else
      .all [fact source "Das Kind hat wirksam in diese Bestimmung eingewilligt oder sich ihr angeschlossen"
          participation.actualChildConsentOrJoinder,
        match participation.action with
        | none => gap source "Erklärung des Kindes oder seiner zulässigen Vertretung für genau diese Namensbestimmung"
        | some action =>
          let ageAtAct := if action.act.atTime == matter.atTime then
              match participation.completedYearsAtChildAct with
              | .found stated => if stated == age then .found age else .disputed
              | .unknown => .found age
              | .disputed => .disputed
            else participation.completedYearsAtChildAct
          .all [ageAtAct.checked "Das vollendete Alter bei der tatsächlichen Erklärung des Kindes ist gesondert bestimmt"
              [source] fun actingAge =>
                if (action.act.atTime > matter.atTime && actingAge < age) ||
                    (action.act.atTime < matter.atTime && actingAge > age) then
                  fact source "Die Altersbelege zum konkreten Auslöser und zum konkreten Kindesakt widersprechen der bekannten Zeitfolge" .disputed
                else if actingAge < 14 then action.scope context action.makers source else
                    let limited := fact source "Bei der tatsächlichen Kindeserklärung besteht beschränkte Geschäftsfähigkeit"
                      participation.limitedTransactionalCapacity
                    .any [.all [.deny limited,action.scope context action.makers source],
                      .all [limited,action.scope context [context.family.child] source,
                        fact source "Der gesetzliche Vertreter hat der persönlichen Erklärung des Kindes zugestimmt"
                          participation.assentByLegalRepresentative]],
            .check "Die festgestellte Kindesmitwirkung nach der Geburt hat eine konkret erklärende Person"
              (!action.makers.isEmpty && context.birth.atTime ≤ action.act.atTime),
            PaidBusinessManagement.chronology source [matter,action.act,action.received],
            if registryFormAlsoRequired then action.authenticated source else .top]]]

def ChildParticipation.requireFromFive (participation : ChildParticipation) (matter : NameDeclaration)
    (context : ChildContext) (registryFormAlsoRequired : Bool) (source : String) : Guard :=
  participation.requireFromFiveForEvent matter.act context registryFormAlsoRequired source

inductive ParentPermission where
  | consent (act : NameDeclaration) (legallyForThisFiling : Evidence)
  | deceased (person : String) (death : Occurrence) (priorAtSharedTick : Evidence)
  | replacedByCourt (decision : Occurrence) (forThisPersonAndAct servesChildWelfare : Evidence)
  | affirmativelyMissing (checked : Evidence)
  | unknown | disputed
  deriving Repr

def ParentPermission.satisfied (permission : ParentPermission) (other : String) (matter : NameDeclaration)
    (context : ChildContext) (waivedAtDeath courtMayReplace : Bool) (source : String) : Guard :=
  match permission with
  | .consent statement related => .all [
    statement.scope context [other] source, statement.authenticated source,
    PaidBusinessManagement.chronology source [matter.act,matter.received,statement.act,statement.received],
    fact source "Die wirksam erklärte Einwilligung bezieht sich auf genau diese Namensbestimmung" related]
  | .deceased person death atShared => .all [
    .check "Die gesetzliche Ausnahme erfasst den Tod genau dieser Person" (waivedAtDeath && person == other && !death.name.isEmpty),
    death.observed context.assessedAt "Festgestellter Tod der Person, deren Einwilligung sonst erforderlich wäre" [source],
    PaidBusinessManagement.chronology source [death,matter.act],
    PaidBusinessManagement.ordered source "Die Person war bei der Namenserteilung bereits verstorben" death matter.act atShared]
  | .replacedByCourt decision covered welfare => .all [
    .check "Der gesetzlich vorgesehene gerichtliche Ersatz hat eine konkret bezeichnete Entscheidung" (courtMayReplace && !decision.name.isEmpty),
    decision.observed context.assessedAt "Gerichtliche Entscheidung als Ersatz für die konkret erforderliche Einwilligung" [source],
    fact source "Die geprüfte Namensänderung dient dem Wohl des Kindes" welfare,
    fact source "Die gerichtliche Entscheidung ersetzt wirksam genau die Einwilligung dieser Person für die bezeichnete Bestimmung" covered]
  | .affirmativelyMissing checked =>
    if checked == .yes then .bottom
    else fact source "Einwilligung oder gesetzlich zugelassener Ersatz ist weiterhin zu prüfen"
      (if checked == .disputed then .disputed else .unknown)
  | .unknown => gap source "Einwilligung der anderen Person oder der einschlägige gesetzliche Ersetzungsweg"
  | .disputed => fact source "Die konkrete Einwilligung oder ihr Ersatz ist streitig" .disputed

inductive DeterminationKind where
  | wholeOrSubset (sourceName : NameAt) (chosen : MarriedNames.SingleSelection)
  | combined (first second : NameAt) (firstComponent secondComponent : String)
      (firstBeforeSecond : Bool) (expresslyNoHyphen : Evidence)
  deriving Repr

def DeterminationKind.name : DeterminationKind → Datum RecordedFamilyName
  | .wholeOrSubset original chosen => .found (chosen.name original.name)
  | .combined _ _ first second firstBeforeSecond without =>
    let (a,b) := if firstBeforeSecond then (first,second) else (second,first)
    match without with
    | .yes => .found ⟨a ++ " " ++ b,[a,b]⟩
    | .no => .found ⟨a ++ "-" ++ b,[a,b]⟩
    | .unknown => .unknown
    | .disputed => .disputed

private def selectsParts : List String → List String → Bool
  | [],_ => true
  | next :: rest,original => original.contains next && selectsParts rest (original.erase next)

def DeterminationKind.legalComponents (choice : DeterminationKind) (parentA parentB : String) (atTime : Tick)
    (source : String) : Guard := match choice with
  | .wholeOrSubset original chosen => .all [
    .check "Der ausgewählte Familienname steht einem der beiden maßgeblichen Elternteile zu"
      (original.person == parentA || original.person == parentB),
    original.matching original.person atTime source,
    match chosen with
    | .whole => .top
    | .subset name rendering => .all [
      .check "Aus einem mehrteiligen Namen stammen genau die bestimmten Bestandteile"
        (wellFormedName name && name.components.length < original.name.components.length &&
          selectsParts name.components original.name.components),
      fact source "Die angegebene rechtliche Schreibweise entspricht der erklärten Auswahl" rendering]]
  | .combined first second a b _ noHyphen => .all [
    .check "Je ein Name stammt von je einem der beiden maßgeblichen Elternteile"
      ((first.person == parentA && second.person == parentB) || (first.person == parentB && second.person == parentA)),
    first.matching first.person atTime source,second.matching second.person atTime source,
    .check "Für den Doppelnamen wird genau ein bestimmter Bestandteil je Elternteil gewählt"
      (!a.isEmpty && first.name.components.contains a && !b.isEmpty && second.name.components.contains b),
    let spelling := fact source "Die Erklärung sieht ausdrücklich einen Doppelnamen ohne Bindestrich vor" noHyphen
    .any [spelling,.deny spelling]]

end GermanLegalLean.BGB.ChildNameBasis
