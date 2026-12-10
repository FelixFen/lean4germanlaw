import GermanLegalLean.Statutes.BGB.MarriageImpediments

namespace GermanLegalLean.BGB.MarriageConduct

open MarriageImpediments (Case Key)
open KinshipAndParentage (Event)

abbrev lifetimeSource := "bgb.1353.1.1.marriage-is-entered-into-for-life"
abbrev communitySource := "bgb.1353.1.2.duty-to-marital-community"
abbrev responsibilitySource := "bgb.1353.1.2.responsibility-for-each-other"
abbrev restorationExceptionSource := "bgb.1353.2.1.no-duty-to-restore-community-in-case-of-abuse-or-breakdown"
abbrev householdAgreementSource := "bgb.1356.1.1.household-management-by-mutual-agreement"
abbrev householdLeadershipSource := "bgb.1356.1.2.independent-leadership-of-entrusted-household"
abbrev employmentSource := "bgb.1356.2.1.both-spouses-may-work"
abbrev considerationSource := "bgb.1356.2.2.required-consideration-in-employment"
abbrev transactionPowerSource := "bgb.1357.1.1.transactions-for-reasonable-family-needs"
abbrev transactionEffectsSource := "bgb.1357.1.2.both-spouses-acquire-rights-and-obligations"
abbrev restrictionSource := "bgb.1357.2.1.spouse-may-limit-or-exclude-power"
abbrev removalSource := "bgb.1357.2.1.court-removes-restriction-without-sufficient-grounds-on-application"
abbrev thirdPartySource := "bgb.1357.2.2.third-party-effect-subject-to-section-1412"
abbrev separationSource := "bgb.1357.3.1.no-family-needs-power-while-living-apart"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def gap (source label : String) : Guard := fact source label .unknown

def checkedBefore (source label : String) (earlier later : Tick) : Guard :=
  if earlier == later then gap source (label ++ ". Bei gleicher Zeitmarke ist die Reihenfolge ungeklärt")
  else .check label (earlier < later)

private def emit (id subject outcome : String) (sources : List String) (test : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id,sources,subject,outcome,test,if test.established then time else none⟩

structure LivingMarriage where
  wedding : Case
  relevantAt : Tick
  validMarriageConcluded : Evidence := .unknown
  marriageSubsistsAtRelevantTime : Evidence := .unknown
  deriving Repr

def LivingMarriage.formed (m : LivingMarriage) (source : String) : Guard := .all [
  m.wedding.scope [source],
  fact source "Die bezeichnete Ehe wurde rechtlich wirksam geschlossen" m.validMarriageConcluded]

def LivingMarriage.current (m : LivingMarriage) (source : String) : Guard := .all [
  m.formed source,
  .check "Der Stichtag liegt seit der Eheschließung im beurteilten Zeitraum"
    (m.wedding.atTime ≤ m.relevantAt && m.relevantAt ≤ m.wedding.asOf),
  fact source "Die konkrete Ehe besteht zum beurteilten Zeitpunkt rechtlich" m.marriageSubsistsAtRelevantTime]

def LivingMarriage.spouse (m : LivingMarriage) (person source : String) : Guard := .all [
  m.current source,.check "Die Person ist einer der beiden Ehegatten" (m.wedding.key.contains person)]

def LivingMarriage.reciprocal (m : LivingMarriage) (first second source : String) : Guard := .all [
  m.spouse first source,
  .check "Die andere Person ist der konkret andere Ehegatte"
    (m.wedding.key.contains second && first != second)]

def LivingMarriage.personalRules (m : LivingMarriage) (who : String) : List (Branch String) :=
  [emit "marriage-concluded-for-life" m.wedding.key.marriage
    "Die wirksam geschlossene Ehe zweier Personen ist nach der gesetzlichen Regel auf Lebenszeit geschlossen."
    [lifetimeSource] (m.formed lifetimeSource) (some m.wedding.atTime),
   emit "spouse-owes-marital-community" who
    "Der Ehegatte ist dem anderen zur ehelichen Lebensgemeinschaft verpflichtet."
    [communitySource] (m.spouse who communitySource) (some m.relevantAt),
   emit "spouse-bears-responsibility-for-other-spouse" who
    "Der Ehegatte trägt für den anderen Ehegatten Verantwortung."
    [responsibilitySource] (m.spouse who responsibilitySource) (some m.relevantAt),
   emit "household-arrangements-require-agreement" m.wedding.key.marriage
    "Die Ehegatten regeln die Haushaltsführung im gegenseitigen Einvernehmen."
    [householdAgreementSource] (m.current householdAgreementSource) (some m.relevantAt),
   emit "spouse-may-work" who "Der Ehegatte ist zur Erwerbstätigkeit berechtigt."
    [employmentSource] (m.spouse who employmentSource) (some m.relevantAt)]

structure RestorationDemand where
  marriage : Key
  id : String
  fromSpouse : String
  forSpouse : String
  atTime : Tick
  concernsRestorationOfMaritalCommunity : Evidence := .unknown
  demandAbusesRight : Evidence := .unknown
  marriageHasBrokenDown : Evidence := .unknown
  deriving Repr

def RestorationDemand.exception (d : RestorationDemand) (m : LivingMarriage) : Guard :=
  let source := restorationExceptionSource
  .all [m.reciprocal d.fromSpouse d.forSpouse source,
    .check "Verlangen und Stichtag betreffen dieselbe Ehe"
      (d.marriage == m.wedding.key && d.atTime == m.relevantAt && !d.id.isEmpty),
    fact source "Der Ehegatte verlangt konkret die Herstellung der ehelichen Lebensgemeinschaft"
      d.concernsRestorationOfMaritalCommunity,
    .any [fact source "Das konkrete Verlangen ist rechtsmissbräuchlich" d.demandAbusesRight,
      fact source "Die konkrete Ehe ist gescheitert" d.marriageHasBrokenDown]]

def RestorationDemand.rule (d : RestorationDemand) (m : LivingMarriage) : Branch String :=
  emit "spouse-need-not-comply-with-restoration-demand" d.forSpouse
    "Der Ehegatte muss diesem Verlangen nach Herstellung der Lebensgemeinschaft nicht Folge leisten."
    [restorationExceptionSource] (d.exception m) (some d.atTime)

structure HouseholdDelegation where
  marriage : Key
  spouse : String
  atTime : Tick
  household : String
  managementEntrustedToThisSpouse : Evidence := .unknown
  deriving Repr

def HouseholdDelegation.leads (d : HouseholdDelegation) (m : LivingMarriage) : Guard :=
  let source := householdLeadershipSource
  .all [m.spouse d.spouse source,
    .check "Haushalt, Ehe und maßgeblicher Zeitpunkt sind zugeordnet"
      (d.marriage == m.wedding.key && d.atTime == m.relevantAt && !d.household.isEmpty),
    fact source "Die Haushaltsführung für diesen Haushalt ist diesem Ehegatten überlassen"
      d.managementEntrustedToThisSpouse]

def HouseholdDelegation.rule (d : HouseholdDelegation) (m : LivingMarriage) : Branch String :=
  emit "entrusted-spouse-leads-household-independently" d.spouse
    "Der Ehegatte leitet den ihm überlassenen Haushalt in eigener Verantwortung."
    [householdLeadershipSource] (d.leads m) (some d.atTime)

structure EmploymentReview where
  marriage : Key
  worker : String
  occupation : String
  atTime : Tick
  actualChoiceOrExercise : Evidence := .unknown
  deriving Repr

def EmploymentReview.considerationOwed (e : EmploymentReview) (m : LivingMarriage) : Guard :=
  let source := considerationSource
  .all [m.spouse e.worker source,
    .check "Erwerbstätigkeit, Ehe und Zeitpunkt der Wahl oder Ausübung sind bezeichnet"
      (e.marriage == m.wedding.key && e.atTime == m.relevantAt && !e.occupation.isEmpty),
    fact source "Es geht um die Wahl oder Ausübung dieser Erwerbstätigkeit" e.actualChoiceOrExercise]

def EmploymentReview.rule (e : EmploymentReview) (m : LivingMarriage) : Branch String :=
  emit "spouse-owes-consideration-in-employment" e.worker
    "Der Ehegatte hat bei dieser Wahl oder Ausübung auf die Belange des anderen und der Familie gebotene Rücksicht zu nehmen."
    [considerationSource] (e.considerationOwed m) (some e.atTime)

inductive RestrictionKind where
  | limited | excluded | unknown | disputed
  deriving Repr

structure Restriction where
  marriage : Key
  id : String
  bySpouse : String
  restrictedSpouse : String
  effective : Event := {}
  kind : RestrictionKind := .unknown
  validDeclarationOfThisRestriction : Evidence := .unknown
  deriving Repr

def Restriction.operative (r : Restriction) (m : LivingMarriage) (source : String) : Guard := .all [
  m.reciprocal r.bySpouse r.restrictedSpouse source,
  .check "Beschränkung oder Ausschluss betreffen genau diese Ehe"
    (r.marriage == m.wedding.key && !r.id.isEmpty),
  r.effective.byCutoff source "Zeitpunkt der rechtlichen Wirksamkeit der Beschränkung oder des Ausschlusses" m.wedding.asOf,
  (match r.effective.time with
  | some time => .check "Die Ehe bestand bereits bei der Wirksamkeit der Einschränkung"
      (m.wedding.atTime ≤ time)
  | none => gap source "Die Wirksamkeit der Einschränkung ist zeitlich zugeordnet"),
  fact source "Diese Beschränkung oder dieser Ausschluss wurde wirksam erklärt" r.validDeclarationOfThisRestriction,
  fact source "Die Ausübung der Befugnis ist eine Beschränkung oder ein Ausschluss nach § 1357 Absatz 2" (match r.kind with
    | .limited | .excluded => .yes | .unknown => .unknown | .disputed => .disputed)]

def Restriction.rule (r : Restriction) (m : LivingMarriage) : Branch String :=
  emit "spouse-has-imposed-identified-restriction" r.id
    "Der Ehegatte hat die bezeichnete Beschränkung oder den Ausschluss der Geschäftsbesorgungsbefugnis wirksam erklärt."
    [restrictionSource] (.all [r.operative m restrictionSource,
      match r.effective.time with
      | some time => .check "Die Einschränkung ist zum maßgeblichen Stichtag bereits wirksam" (time ≤ m.relevantAt)
      | none => gap restrictionSource "Wirksamkeitszeitpunkt der Einschränkung ist festgestellt"]) r.effective.time

structure RemovalApplication where
  marriage : Key
  restriction : String
  docket : String
  court : String
  applicant : String
  received : Event := {}
  admissibleApplication : Evidence := .unknown
  sufficientGroundForRestriction : Evidence := .unknown
  deriving Repr

def RemovalApplication.requiresRemoval (a : RemovalApplication) (r : Restriction) (m : LivingMarriage) : Guard :=
  let source := removalSource
  .all [r.operative m source,
    .check "Das familiengerichtliche Verfahren betrifft die Einschränkung und den betroffenen Ehegatten"
      (a.marriage == r.marriage && a.restriction == r.id && a.applicant == r.restrictedSpouse &&
        !a.docket.isEmpty && !a.court.isEmpty),
    a.received.byCutoff source "Der auf die Aufhebung der Einschränkung gerichtete Antrag ging ein" m.relevantAt,
    (match r.effective.time,a.received.time with
    | some came,some requested => checkedBefore source "Die zugeordnete Einschränkung ging dem Antrag voraus" came requested
    | _,_ => gap source "Zeitliche Zuordnung von Einschränkung und Antrag"),
    fact source "Für das zuständige Familiengericht liegt ein rechtlich ausreichender Antrag vor" a.admissibleApplication,
    .deny (fact source "Für diese Einschränkung besteht ein ausreichender Grund" a.sufficientGroundForRestriction)]

def RemovalApplication.rule (a : RemovalApplication) (r : Restriction) (m : LivingMarriage) : Branch String :=
  emit "family-court-must-remove-unjustified-restriction" r.id
    "Das Familiengericht hat die Einschränkung auf den zugeordneten Antrag aufzuheben."
    [removalSource] (a.requiresRemoval r m) a.received.time

structure EffectiveRemoval where
  marriage : Key
  restriction : String
  effective : Event := {}
  exactRemovalLegallyEffective : Evidence := .unknown
  deriving Repr

inductive RemovalHistory where
  | noneThroughTransaction (complete : Evidence)
  | removed (record : EffectiveRemoval)
  | unknown | disputed
  deriving Repr

structure Transaction where
  marriage : Key
  id : String
  spouse : String
  otherSpouse : String
  thirdParty : String
  atTime : Tick
  reasonableFamilyNeed : Evidence := .unknown
  spousesLiveApart : Evidence := .unknown
  concluded : Evidence := .unknown
  circumstancesExcludeJointEffects : Evidence := .unknown
  deriving Repr

def Transaction.bound (t : Transaction) (m : LivingMarriage) (source : String) : Guard := .all [
  m.reciprocal t.spouse t.otherSpouse source,
  .check "Geschäft, Ehegatten, dritte Person und Geschäftszeitpunkt sind einander zugeordnet"
    (t.marriage == m.wedding.key && t.atTime == m.relevantAt && !t.id.isEmpty && !t.thirdParty.isEmpty &&
      !m.wedding.key.contains t.thirdParty)]

def Transaction.familyNeedPower (t : Transaction) (m : LivingMarriage) : Guard := .all [
  t.bound m transactionPowerSource,
  fact transactionPowerSource "Das Geschäft deckt den angemessenen Lebensbedarf der Familie" t.reasonableFamilyNeed,
  .deny (fact separationSource "Die Ehegatten leben zum Zeitpunkt des Geschäfts getrennt" t.spousesLiveApart)]

def Transaction.separationRule (t : Transaction) (m : LivingMarriage) : Branch String :=
  emit "family-need-rule-inapplicable-during-separation" t.id
    "§ 1357 Absatz 1 gilt für dieses Geschäft während des Getrenntlebens nicht."
    [separationSource] (.all [t.bound m separationSource,
      fact separationSource "Die Ehegatten lebten bei Vornahme des Geschäfts getrennt" t.spousesLiveApart]) (some t.atTime)

structure RestrictionAtTransaction where
  record : Restriction
  transaction : String
  coversThisTransaction : Evidence := .unknown
  removal : RemovalHistory
  deriving Repr

def RestrictionAtTransaction.active (r : RestrictionAtTransaction) (t : Transaction) (m : LivingMarriage) : Guard :=
  let source := restrictionSource
  let entry := r.record
  if r.transaction != t.id || entry.marriage != t.marriage || entry.restrictedSpouse != t.spouse then
    gap source "Einschränkungsbefund muss sich auf die handelnde Person und dieses konkrete Geschäft beziehen"
  else .all [t.bound m source,entry.operative m source,
    fact source "Das bezeichnete Geschäft fällt unter den sachlichen Umfang der Beschränkung"
      r.coversThisTransaction,
    (match entry.effective.time with
    | some atTime => checkedBefore source "Einschränkung war vor Vornahme des Geschäfts wirksam" atTime t.atTime
    | none => gap source "Wirksamkeitszeitpunkt der Einschränkung steht fest"),
    match r.removal with
    | .noneThroughTransaction .yes => fact source "Fehlen einer früheren wirksamen Aufhebung bis zum Geschäft ist belegt" .yes
    | .noneThroughTransaction .disputed => fact source "Fehlen einer früheren wirksamen Aufhebung bis zum Geschäft ist streitig" .disputed
    | .noneThroughTransaction _ => gap source "Fehlen einer früheren wirksamen Aufhebung bis zum Geschäft ist belegt"
    | .removed removed =>
      if removed.marriage != entry.marriage || removed.restriction != entry.id then
        gap source "Aufhebung gehört zur tatsächlich festgestellten Einschränkung"
      else match removed.exactRemovalLegallyEffective,removed.effective.occurred,removed.effective.time,entry.effective.time with
        | .yes,.yes,some lifted,some imposed =>
          if lifted ≤ m.wedding.asOf then .all [
            checkedBefore source "Wirksame Einschränkung ging ihrer Aufhebung voraus" imposed lifted,
            checkedBefore source "Geschäft liegt vor der wirksamen Aufhebung" t.atTime lifted]
          else gap source "Die Aufhebung ist nur für einen Zeitpunkt nach dem Prüfungsstichtag angegeben"
        | .disputed,_,_,_ | _,.disputed,_,_ => fact source "Die Wirksamkeit der bezeichneten Aufhebung ist streitig" .disputed
        | _,_,_,_ => gap source "Eine rechtswirksame Aufhebung der Einschränkung ist zeitlich zugeordnet"
    | .unknown => gap source "Ob bei Vornahme des Geschäfts eine gerichtliche Aufhebung wirksam war, ist ungeklärt"
    | .disputed => fact source "Bestand der konkreten Beschränkung beim Geschäft ist streitig" .disputed]

inductive RestrictionHistory where
  | noneThroughTransaction (complete : Evidence)
  | reviewed (r : RestrictionAtTransaction)
  | unknown | disputed
  deriving Repr

def RestrictionHistory.relevant (h : RestrictionHistory) (t : Transaction) (m : LivingMarriage) : Guard :=
  match h with
  | .noneThroughTransaction .yes => .bottom
  | .reviewed r => r.active t m
  | .noneThroughTransaction .disputed | .disputed =>
    fact restrictionSource "Eine bei diesem Geschäft wirksame Einschränkung ist streitig" .disputed
  | .noneThroughTransaction _ | .unknown => gap restrictionSource "Bestand einer Einschränkung für dieses Geschäft ist aufgeklärt"

inductive RelianceSetting where
  | transaction
  | finalJudgment (docket : String) (pending final : Event) (sameTransactionAndThirdParty : Evidence)
  deriving Repr

structure ThirdPartyReview where
  marriage : Key
  transaction : String
  restriction : String
  person : String
  atTime : Tick
  knewOfRestriction : Evidence := .unknown
  absenceOfKnowledgeDueToGrossNegligence : Evidence := .unknown
  deriving Repr

def RelianceSetting.relevantTime (e : RelianceSetting) (t : Transaction) : Option Tick :=
  match e with | .transaction => some t.atTime | .finalJudgment _ pending _ _ => pending.time

def RelianceSetting.applies (e : RelianceSetting) (t : Transaction) (m : LivingMarriage) : Guard :=
  let source := thirdPartySource
  match e with
  | .transaction => fact source "Geprüft wird eine Einwendung gegen dieses Rechtsgeschäft" .yes
  | .finalJudgment docket pending final related => .all [
    .check "Das Verfahren ist eindeutig bezeichnet" !docket.isEmpty,
    pending.byCutoff source "Eintritt der Rechtshängigkeit des bezeichneten Verfahrens" m.wedding.asOf,
    final.byCutoff source "Das bezeichnete Urteil ist rechtskräftig" m.wedding.asOf,
    fact source "Verfahren und Urteil betreffen dieses Geschäft, einen Ehegatten und genau diesen Dritten" related,
    match pending.time,final.time with
    | some began,some ended => .all [
      .check "Rechtshängigkeit folgt dem geprüften Geschäft" (t.atTime ≤ began),
      checkedBefore source "Rechtshängigkeit liegt vor der Rechtskraft der Entscheidung" began ended]
    | _,_ => gap source "Zeitpunkte von Rechtshängigkeit und Rechtskraft sind festgestellt"]

def ThirdPartyReview.knows (k : ThirdPartyReview) (e : RelianceSetting) (r : Restriction)
    (t : Transaction) (m : LivingMarriage) : Guard :=
  let source := thirdPartySource
  if k.marriage != t.marriage || k.transaction != t.id || k.restriction != r.id || k.person != t.thirdParty ||
      e.relevantTime t != some k.atTime then
    gap source "Kenntnisbefund betrifft genau die Einschränkung, die dritte Person und den für diese Einwendung gesetzlichen Zeitpunkt"
  else
    let knowledge := k.knewOfRestriction
    let grossIgnorance := k.absenceOfKnowledgeDueToGrossNegligence
    let consistent := match knowledge,grossIgnorance with
      | .yes,.yes | .disputed,_ | _,.disputed =>
        fact source "Kenntnis und grob fahrlässige Unkenntnis sind zum selben Zeitpunkt widersprüchlich belegt" .disputed
      | _,_ => .top
    .all [e.applies t m,consistent,
      .any [fact source "Die dritte Person kannte die Einschränkung zum gesetzlichen Zeitpunkt" knowledge,
        fact source "Die Einschränkung blieb dieser Person nur infolge grober Fahrlässigkeit unbekannt" grossIgnorance]]

structure TransactionReview where
  transaction : Transaction
  restriction : RestrictionHistory
  thirdPartyAtTransaction : Option ThirdPartyReview := none
  deriving Repr

def TransactionReview.restrictionOpposable (r : TransactionReview) (m : LivingMarriage) (e : RelianceSetting)
    (knowledge : Option ThirdPartyReview) : Guard :=
  let t := r.transaction
  match r.restriction with
  | .reviewed file => .all [file.active t m,
    match knowledge with
    | some k => k.knows e file.record t m
    | none => gap thirdPartySource "Kenntnis oder grob fahrlässige Unkenntnis der dritten Person ist für den gesetzlichen Zeitpunkt beurteilt"]
  | history => history.relevant t m

def TransactionReview.jointEffects (r : TransactionReview) (m : LivingMarriage) : Guard :=
  let t := r.transaction
  .all [t.familyNeedPower m,
    fact transactionEffectsSource "Das konkret bezeichnete Geschäft wurde rechtlich vorgenommen" t.concluded,
    .deny (fact transactionEffectsSource "Die Umstände schließen die Wirkung für beide Ehegatten aus"
      t.circumstancesExcludeJointEffects),
    .deny (r.restrictionOpposable m .transaction r.thirdPartyAtTransaction)]

def TransactionReview.rules (r : TransactionReview) (m : LivingMarriage) : List (Branch String) :=
  let t := r.transaction
  [emit "spouse-may-act-for-family-needs" t.id
    "Der Ehegatte hat für den bezeichneten Familienbedarf die gesetzliche Befugnis, für den anderen Ehegatten mitzuhandeln."
    [transactionPowerSource] (.all [t.familyNeedPower m,.deny (r.restriction.relevant t m)]) (some t.atTime),
   emit "transaction-entitles-and-obliges-both-spouses" t.id
    "Das Geschäft berechtigt und verpflichtet beide Ehegatten nach § 1357 Absatz 1."
    [transactionEffectsSource] (r.jointEffects m) (some t.atTime),
   t.separationRule m,
   emit "restriction-opposable-in-transaction" t.id
    "Im konkreten Geschäft kann die Einschränkung gegenüber der dritten Person geltend gemacht werden."
    [thirdPartySource] (r.restrictionOpposable m .transaction r.thirdPartyAtTransaction) (some t.atTime)]

def TransactionReview.judgmentRule (r : TransactionReview) (m : LivingMarriage) (e : RelianceSetting)
    (knowledge : Option ThirdPartyReview) : Branch String :=
  let guard := match e with
    | .finalJudgment .. => r.restrictionOpposable m e knowledge
    | .transaction => .bottom
  emit "restriction-opposable-in-judgment" r.transaction.id
    "Für die Einwendung gegen das bezeichnete rechtskräftige Urteil sind die Voraussetzungen aus § 1357 Absatz 2 Satz 2 erfüllt."
    [thirdPartySource] guard (match e with | .finalJudgment _ _ final _ => final.time | .transaction => none)

namespace Examples

private def key : Key := ⟨"Ehe M-712", "Selma Kirsch", "Jana Ahr"⟩
private def review : LivingMarriage := ⟨⟨key,100,220,.yes,.yes⟩,150,.yes,.yes⟩
private def restore : RestorationDemand := ⟨key,"R12",key.first,key.second,150,.yes,.no,.yes⟩
private def household : HouseholdDelegation := ⟨key,key.second,150,"Wohnung Gartenstraße",.yes⟩
private def profession : EmploymentReview := ⟨key,key.first,"Betriebstätigkeit T-50",150,.yes⟩
private def business : Transaction := ⟨key,"Einkauf Q-31",key.first,key.second,"Haushaltsbedarf Ried",150,.yes,.no,.yes,.no⟩
private def restriction : Restriction := ⟨key,"B-43",key.second,key.first,.known 111,.excluded,.yes⟩
private def heldRestriction : RestrictionAtTransaction := ⟨restriction,business.id,.yes,.noneThroughTransaction .yes⟩
private def noRestriction : TransactionReview := ⟨business,.noneThroughTransaction .yes,none⟩
private def knowing : ThirdPartyReview := ⟨key,business.id,restriction.id,business.thirdParty,150,.yes,.no⟩
private def ignorant : ThirdPartyReview := {knowing with knewOfRestriction := .no}
private def inconsistentKnowledge : ThirdPartyReview := {knowing with absenceOfKnowledgeDueToGrossNegligence := .yes}
private def withRestriction : TransactionReview := ⟨business,.reviewed heldRestriction,some knowing⟩
private def removal : RemovalApplication := ⟨key,restriction.id,"F-1184","Familiengericht Linde",key.first,.known 142,.yes,.no⟩
private def judgment : RelianceSetting := .finalJudgment "J-24" (.known 175) (.known 203) .yes
private def atPendency : ThirdPartyReview := {knowing with atTime := 175,knewOfRestriction := .no,absenceOfKnowledgeDueToGrossNegligence := .yes}

private def unsettled (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem legal_conclusion_and_present_spousal_duties_have_different_time_conditions :
    (review.formed lifetimeSource).established ∧ (review.spouse key.first communitySource).established ∧
    (review.spouse key.second responsibilitySource).established ∧
    ({review with marriageSubsistsAtRelevantTime := .no}.formed lifetimeSource).established ∧
    ({review with marriageSubsistsAtRelevantTime := .no}.spouse key.first communitySource).established false := by decide

theorem abuse_or_breakdown_justifies_refusing_the_specific_demand :
    (restore.exception review).established ∧
    ({restore with marriageHasBrokenDown := .no,demandAbusesRight := .yes}.exception review).established ∧
    ({restore with marriageHasBrokenDown := .no}.exception review).established false ∧
    unsettled ({restore with marriageHasBrokenDown := .unknown}.exception review) ∧
    ({restore with forSpouse := "Dritte Person"}.exception review).established false := by decide

theorem household_leadership_and_duties_in_employment_depend_on_the_specific_role :
    (review.current householdAgreementSource).established ∧ (household.leads review).established ∧
    ({household with managementEntrustedToThisSpouse := .no}.leads review).established false ∧
    (review.spouse key.first employmentSource).established ∧ (review.spouse key.second employmentSource).established ∧
    (profession.considerationOwed review).established ∧
    ({profession with atTime := 143}.considerationOwed review).established false := by decide

theorem power_and_joint_effects_require_family_need_and_existing_community :
    (business.familyNeedPower review).established ∧ (noRestriction.jointEffects review).established ∧
    ({noRestriction with transaction := {business with concluded := .no}}.jointEffects review).established false ∧
    ({business with spousesLiveApart := .yes}.familyNeedPower review).established false ∧
    unsettled ({business with spousesLiveApart := .unknown}.familyNeedPower review) ∧
    ({noRestriction with transaction := {business with circumstancesExcludeJointEffects := .yes}}.jointEffects review).established false := by decide

theorem a_court_duty_to_remove_does_not_itself_remove_the_declared_restriction :
    (removal.requiresRemoval restriction review).established ∧
    ({removal with sufficientGroundForRestriction := .yes}.requiresRemoval restriction review).established false ∧
    (heldRestriction.active business review).established ∧
    ({heldRestriction with removal := .removed ⟨key,restriction.id,.known 144,.yes⟩}.active business review).established false ∧
    ({heldRestriction with removal := .removed ⟨key,restriction.id,.known 166,.yes⟩}.active business review).established := by decide

theorem knowledge_at_the_transaction_and_at_pendency_are_distinct :
    (withRestriction.restrictionOpposable review .transaction (some knowing)).established ∧
    (withRestriction.jointEffects review).established false ∧
    ({withRestriction with thirdPartyAtTransaction := some ignorant}.jointEffects review).established ∧
    unsettled ({withRestriction with thirdPartyAtTransaction := none}.jointEffects review) ∧
    (withRestriction.judgmentRule review judgment (some atPendency)).supported ∧
    unsettled (withRestriction.judgmentRule review judgment (some knowing)).guard := by decide

theorem known_and_grossly_unknown_at_the_same_time_is_a_disputed_input :
    let exact := inconsistentKnowledge.knows .transaction restriction business review
    let jointlyBound := {withRestriction with thirdPartyAtTransaction := some inconsistentKnowledge}.jointEffects review
    let knownOnly := {knowing with absenceOfKnowledgeDueToGrossNegligence := .unknown}
    let unawareThroughGrossNegligence := {ignorant with absenceOfKnowledgeDueToGrossNegligence := .yes}
    unsettled exact ∧ exact.premises.any (·.evidence == .disputed) ∧ unsettled jointlyBound ∧
    (knownOnly.knows .transaction restriction business review).established ∧
    (unawareThroughGrossNegligence.knows .transaction restriction business review).established := by decide

private def demo (id description : String) (rows : List (Branch String)) : PackageCase :=
  ⟨"MC-" ++ id,description,rows,some review.wedding.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "MARITAL-DUTIES" "Die wirksam geschlossene Ehe besteht am Stichtag. Geprüft werden die auf die Ehe und die konkreten Ehegatten bezogenen Pflichten und Befugnisse."
    (review.personalRules key.first ++ [household.rule review,profession.rule review]),
  demo "NO-MARRIAGE-AT-REVIEW" "Die Ehe wurde ursprünglich geschlossen. Am späteren Stichtag ist sie beendet."
    ({review with marriageSubsistsAtRelevantTime := .no}.personalRules key.first),
  demo "NO-HOUSEHOLD-DELEGATION" "Der Ehegattin wurde die Haushaltsführung nicht überlassen."
    [{household with managementEntrustedToThisSpouse := .no}.rule review],
  demo "WRONG-TIME-EMPLOYMENT" "Befund zur Erwerbstätigkeit betrifft einen anderen Zeitpunkt."
    [{profession with atTime := 143}.rule review],
  demo "FAILED-MARRIAGE" "Die Ehe ist gescheitert. Die Ehegattin soll auf konkretes Verlangen die Gemeinschaft wiederherstellen."
    [restore.rule review],
  demo "ABUSIVE-DEMAND" "Die Ehe ist nicht gescheitert. Das konkrete Verlangen ist rechtsmissbräuchlich."
    [{restore with marriageHasBrokenDown := .no,demandAbusesRight := .yes}.rule review],
  demo "RESTORATION-EXCEPTIONS-REFUTED" "Rechtsmissbrauch und Scheitern sind beim konkreten Verlangen ausgeschlossen."
    [{restore with marriageHasBrokenDown := .no}.rule review],
  demo "ORDINARY-FAMILY-NEED" "Das rechtswirksame Geschäft deckt den angemessenen Lebensbedarf der zusammenlebenden Familie."
    (noRestriction.rules review),
  demo "LIVING-APART" "Das sonst geeignete Geschäft wurde während des Getrenntlebens vorgenommen."
    ({noRestriction with transaction := {business with spousesLiveApart := .yes}}.rules review),
  demo "EXCLUDED-BY-CIRCUMSTANCES" "Die Umstände dieses Geschäfts schließen eine Wirkung für beide Ehegatten aus."
    ({noRestriction with transaction := {business with circumstancesExcludeJointEffects := .yes}}.rules review),
  demo "RESTRICTION-AND-REMOVAL-PETITION" "Ein Ehegatte hat den anderen wirksam ausgeschlossen. Der betroffene Ehegatte beantragt mangels ausreichenden Grundes die Aufhebung."
    ([restriction.rule review,removal.rule restriction review] ++ withRestriction.rules review),
  demo "SUFFICIENT-GROUND" "Für die konkret erklärte Einschränkung besteht ein ausreichender Grund."
    [{removal with sufficientGroundForRestriction := .yes}.rule restriction review],
  demo "UNINFORMED-THIRD-PARTY" "Die Einschränkung war bei dem Geschäft unbekannt. Grobe Fahrlässigkeit ist widerlegt."
    ({withRestriction with thirdPartyAtTransaction := some ignorant}.rules review),
  demo "THIRD-PARTY-KNOWLEDGE-OPEN" "Über Kenntnis und grob fahrlässige Unkenntnis der dritten Person liegt kein einschlägiger Befund vor."
    ({withRestriction with thirdPartyAtTransaction := none}.rules review),
  demo "INCONSISTENT-THIRD-PARTY-KNOWLEDGE" "Positive Kenntnis und grob fahrlässige Unkenntnis der dritten Person sind für dasselbe Geschäft und denselben Zeitpunkt gleichzeitig belegt."
    ({withRestriction with thirdPartyAtTransaction := some inconsistentKnowledge}.rules review),
  demo "RESTRICTION-LIFTED-BEFORE-TRANSACTION" "Die gerichtliche Aufhebung der Einschränkung wurde bereits vor dem Geschäft wirksam."
    ({withRestriction with restriction := .reviewed {heldRestriction with removal := .removed ⟨key,restriction.id,.known 144,.yes⟩}}.rules review),
  demo "KNOWLEDGE-FOR-JUDGMENT" "Das Urteil ist rechtskräftig. Die Kenntnisfrage wird gesondert bei Eintritt der Rechtshängigkeit geprüft."
    [withRestriction.judgmentRule review judgment (some atPendency),
     withRestriction.judgmentRule review judgment (some knowing)]
]

end Examples

def package : Package := ⟨"marriage-conduct","Eheliche Pflichten, Haushaltsführung und Geschäfte für den Familienbedarf (§§ 1353, 1356–1357 BGB)",Examples.cases⟩

end GermanLegalLean.BGB.MarriageConduct
