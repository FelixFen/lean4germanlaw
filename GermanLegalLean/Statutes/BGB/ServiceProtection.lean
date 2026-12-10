import GermanLegalLean.Statutes.BGB.ServiceIllnessCare

namespace GermanLegalLean.BGB.ServiceProtection

open AvoidanceGrounds (Moment Observation)
open ServiceContracts (ServiceRef ServiceAgreement)
open ServiceIllnessCare (HouseholdReview fact gap checkedEvent compareDates)

abbrev workplaceSource := "bgb.618.1.1.safe-facilities-and-directed-service-within-the-nature-of-the-work"
abbrev householdSource := "bgb.618.2.1.household-protection-health-morals-and-religion"
abbrev damageSource := "bgb.618.3.1.corresponding-liability-rules-for-life-or-health-breach"
abbrev mandatorySource := "bgb.619.1.1.no-advance-waiver-or-restriction-of-statutory-care"

structure DutyRef where
  ref : ServiceRef
  question : String
  deriving Repr, BEq

structure DutyTime where
  agreement : ServiceAgreement
  key : DutyRef
  assessed : Observation
  relationshipInForceForThisDuty : Evidence := .unknown
  deriving Repr

def DutyTime.scoped (r : DutyTime) (src : String) : Guard :=
  r.agreement.inCase r.key.ref src (.all [
    .check "Konkrete Schutzfrage ist bezeichnet" !r.key.question.isEmpty,
    checkedEvent r.agreement r.assessed src "Bezugspunkt der Schutzpflicht",
    fact src "Dienstverhältnis ist im Zeitpunkt der konkret geprüften Schutzpflicht rechtlich in Kraft"
      r.relationshipInForceForThisDuty])

inductive FacilityKind where
  | room | installation | equipment
  deriving Repr

inductive WorkplaceSubject where
  | facility (kind : FacilityKind) (recipientObligedToProvideIt : Evidence)
  | services (underRecipientsInstruction : Evidence) (underRecipientsManagement : Evidence)
  | unknown | disputed
  deriving Repr

def WorkplaceSubject.qualifies : WorkplaceSubject → Guard
  | .facility kind assigned =>
    let facility := match kind with | .room => "Raum" | .installation => "Vorrichtung" | .equipment => "Gerätschaft"
    fact workplaceSource (s!"Der Dienstberechtigte hat {facility} zur Verrichtung der Dienste zu beschaffen") assigned
  | .services instructed managed => .any [
    fact workplaceSource "Die konkrete Dienstleistung erfolgt unter Anordnung des Dienstberechtigten" instructed,
    fact workplaceSource "Die konkrete Dienstleistung erfolgt unter Leitung des Dienstberechtigten" managed]
  | .unknown => gap workplaceSource "Zur Dienstleistung zu beschaffende Einrichtung oder angeordnete oder geleitete Dienste"
  | .disputed => fact workplaceSource "Zu beschaffende Einrichtung oder Anordnung oder Leitung ist streitig" .disputed

structure WorkplaceProtection where
  situation : DutyTime
  work : WorkplaceSubject
  dangerToLife : Evidence := .unknown
  dangerToHealth : Evidence := .unknown
  protectionFeasibleByNatureOfWork : Evidence := .unknown
  actualPrecautionComplies : Evidence := .unknown
  deriving Repr

def WorkplaceProtection.owed (w : WorkplaceProtection) : Guard := .all [
  w.situation.scoped workplaceSource,w.work.qualifies,
  .any [fact workplaceSource "Die Maßnahme schützt vor einer Gefahr für das Leben" w.dangerToLife,
        fact workplaceSource "Die Maßnahme schützt vor einer Gefahr für die Gesundheit" w.dangerToHealth],
  fact workplaceSource "Die konkrete Schutzmaßnahme ist nach der Natur der Dienstleistung möglich"
    w.protectionFeasibleByNatureOfWork]

inductive HouseholdAspect where
  | livingRoom | bedroom | board | workHours | restHours | other
  deriving Repr, BEq

inductive HouseholdInterest where
  | health | morals | religion
  deriving Repr, BEq

structure HouseholdProtection where
  situation : DutyTime
  admission : HouseholdReview
  aspect : HouseholdAspect
  interest : HouseholdInterest
  requiredForThisInterest : Evidence := .unknown
  actualPrecautionComplies : Evidence := .unknown
  deriving Repr

def HouseholdProtection.owed (h : HouseholdProtection) : Guard := .all [
  h.situation.scoped householdSource,
  h.admission.applies h.situation.agreement h.situation.assessed householdSource,
  .check "Geprüft werden Wohn- oder Schlafraum, Verpflegung, Arbeits- oder Erholungszeit" (h.aspect != .other),
  fact householdSource
    (match h.interest with
     | .health => "Die konkret bezeichnete Vorkehrung ist mit Rücksicht auf die Gesundheit erforderlich"
     | .morals => "Die konkret bezeichnete Vorkehrung ist mit Rücksicht auf die Sittlichkeit erforderlich"
     | .religion => "Die konkret bezeichnete Vorkehrung ist mit Rücksicht auf die Religion erforderlich")
    h.requiredForThisInterest]

inductive ProtectionFile where
  | workplace (details : WorkplaceProtection)
  | household (details : HouseholdProtection)
  deriving Repr

def ProtectionFile.situation : ProtectionFile → DutyTime
  | .workplace w => w.situation
  | .household h => h.situation

def ProtectionFile.source : ProtectionFile → String
  | .workplace _ => workplaceSource
  | .household _ => householdSource

def ProtectionFile.owed : ProtectionFile → Guard
  | .workplace w => w.owed
  | .household h => h.owed

def ProtectionFile.fulfillmentEvidence : ProtectionFile → Evidence
  | .workplace w => w.actualPrecautionComplies
  | .household h => h.actualPrecautionComplies

def ProtectionFile.breached (p : ProtectionFile) : Guard := .all [p.owed,
  .deny (fact p.source "Die gerade hier geschuldete Schutzmaßnahme ist rechtlich erfüllt" p.fulfillmentEvidence)]

def ProtectionFile.concernsLifeOrHealth : ProtectionFile → Guard
  | .workplace _ => .top
  | .household h => .check "Geprüfte häusliche Schutzpflicht betrifft Leben oder Gesundheit" (h.interest == .health)

structure InjuryRef where
  protection : DutyRef
  incident : String
  deriving Repr, BEq

inductive InjuryKind where
  | bodilyOrHealth
  | fatal (death : Observation) (deathCausedByThisInjury : Evidence)
  | other | unknown | disputed
  deriving Repr

structure InjuryFile where
  duty : ProtectionFile
  key : InjuryRef
  injuryAt : Observation
  kind : InjuryKind
  injuryCausedByThisBreach : Evidence := .unknown
  responsibilityUnderApplicableDamagesRules : Evidence := .unknown
  deriving Repr

def InjuryFile.physicalHarm (r : InjuryFile) : Guard :=
  match r.kind with
  | .bodilyOrHealth | .fatal .. => .top
  | .other => fact damageSource "Das konkrete Schadensereignis betrifft Leben, Körper oder Gesundheit" .no
  | .unknown => gap damageSource "Konkrete Verletzung von Leben, Körper oder Gesundheit"
  | .disputed => fact damageSource "Die körperliche oder gesundheitliche Verletzung ist streitig" .disputed

def InjuryFile.fatal (r : InjuryFile) : Guard :=
  match r.kind with
  | .fatal death causal => .all [
      checkedEvent r.duty.situation.agreement death damageSource "Der Dienstverpflichtete ist verstorben",
      compareDates r.injuryAt death Moment.noLaterThan damageSource "Der Tod trat seit der konkret bezeichneten Verletzung ein",
      fact damageSource "Der Tod ist auf genau die Verletzung der Lebens- oder Gesundheitsschutzpflicht zurückzuführen" causal]
  | .unknown => gap damageSource "Tod als Folge dieser Verletzung"
  | .disputed => fact damageSource "Tod als Folge dieser Verletzung ist streitig" .disputed
  | _ => .bottom

def InjuryFile.correspondingLiability (r : InjuryFile) : Guard :=
  let duty := r.duty.situation
  if r.key.protection != duty.key then gap damageSource "Schadensakte betrifft genau diese Dienstschutzpflicht"
  else .all [r.duty.breached,r.duty.concernsLifeOrHealth,r.physicalHarm,
    .check "Konkretes Verletzungsereignis ist bezeichnet" !r.key.incident.isEmpty,
    checkedEvent duty.agreement r.injuryAt damageSource "Konkretes Verletzungsereignis ist belegt",
    compareDates duty.assessed r.injuryAt Moment.noLaterThan damageSource "Verletzungsereignis liegt seit der maßgeblichen Schutzpflicht vor",
    fact damageSource "Pflichtverletzung und konkreter Personenschaden sind rechtlich ursächlich verknüpft"
      r.injuryCausedByThisBreach,
    fact damageSource "Die allgemeinen Voraussetzungen der Ersatzpflicht des Dienstberechtigten sind fallbezogen belegt"
      r.responsibilityUnderApplicableDamagesRules]

inductive PeriodicForm where
  | annuity (paymentRulesTakenIntoAccount : Evidence)
  | capital (importantReason : Evidence)
  | unknown | disputed
  deriving Repr

def PeriodicForm.qualifies : PeriodicForm → Guard
  | .annuity e => fact damageSource "Die konkret verlangte Geldrente entspricht den maßgeblichen Zahlungsregeln einschließlich § 760" e
  | .capital e => fact damageSource "Für die Abfindung in Kapital anstelle der Rente liegt ein wichtiger Grund vor" e
  | .unknown => gap damageSource "Verlangt wird eine rechtlich bestimmte Geldrente oder Kapitalabfindung"
  | .disputed => fact damageSource "Art des konkreten Renten- oder Kapitalersatzes ist streitig" .disputed

inductive SupportStanding where
  | alreadyBorn | conceivedBeforeInjury (verified : Evidence) | notConceivedAtInjury
  | unknown | disputed
  deriving Repr

def SupportStanding.qualifies : SupportStanding → Guard
  | .alreadyBorn => .top
  | .conceivedBeforeInjury e => fact damageSource "Der Anspruchsteller war im Zeitpunkt der Verletzung bereits gezeugt" e
  | .notConceivedAtInjury => .bottom
  | .unknown => gap damageSource "Geburt oder Zeugung im Zeitpunkt der Verletzung"
  | .disputed => fact damageSource "Geburt oder Zeugung im Zeitpunkt der Verletzung ist streitig" .disputed

inductive Affinity where
  | spouse | registeredPartner | parent | child | otherPerson
  deriving Repr, BEq

structure EmotionalCloseness where
  relation : Affinity
  relationAtInjury : Evidence := .unknown
  individualCloseness : Evidence := .unknown
  statutoryPresumptionRebutted : Evidence := .unknown
  deriving Repr

def EmotionalCloseness.established (a : EmotionalCloseness) : Guard := .any [
  fact damageSource "Ein besonderes persönliches Näheverhältnis zur Zeit der Verletzung ist individuell nachgewiesen" a.individualCloseness,
  .all [.check "Persönlicher Status fällt unter die gesetzliche Vermutung" (a.relation != .otherPerson),
    fact damageSource "Ehe, Lebenspartnerschaft, Elternschaft oder Kindschaft bestand im Zeitpunkt der Verletzung" a.relationAtInjury,
    .deny (fact damageSource "Die gesetzliche Vermutung des Näheverhältnisses ist widerlegt" a.statutoryPresumptionRebutted)]]

inductive ServicesLocation where
  | household | business | other
  deriving Repr, BEq

inductive DamageConsequence where
  | earningOrAdvancement (specificDisadvantageCaused : Evidence)
  | periodicPersonal (earningCapacityLostOrReduced : Evidence) (needsIncreased : Evidence) (form : PeriodicForm)
  | funeralCosts (claimantMustPayFuneralCosts : Evidence)
  | lostLegalSupport (standing : SupportStanding) (legalSupportRelationAtInjury : Evidence)
      (supportLostThroughDeath : Evidence) (extentOverProbableLifeAssessed : Evidence) (form : PeriodicForm)
  | bereavement (relation : EmotionalCloseness) (actualMentalSuffering : Evidence) (reasonableFinancialAward : Evidence)
  | lostLegalServices (location : ServicesLocation) (servicesObligedByLaw : Evidence)
      (servicesActuallyLost : Evidence) (form : PeriodicForm)
  deriving Repr

def DamageConsequence.citation : DamageConsequence → String
  | .earningOrAdvancement _ => "§ 842"
  | .periodicPersonal .. => "§ 843"
  | .funeralCosts _ => "§ 844 Absatz 1"
  | .lostLegalSupport .. => "§ 844 Absatz 2"
  | .bereavement .. => "§ 844 Absatz 3"
  | .lostLegalServices .. => "§ 845"

def DamageConsequence.thirdParty : DamageConsequence → Bool
  | .earningOrAdvancement _ | .periodicPersonal .. => false
  | _ => true

structure DamageClaim where
  key : InjuryRef
  claimant : String
  allegedDebtor : String
  consequence : DamageConsequence
  deriving Repr

def DamageClaim.conditions (q : DamageClaim) (r : InjuryFile) : Guard :=
  let assessed := fact damageSource
  match q.consequence with
  | .earningOrAdvancement causal =>
    assessed "Rechtlich zurechenbarer Nachteil betrifft den Erwerb oder das Fortkommen des Verletzten" causal
  | .periodicPersonal capacity increased form => .all [
    .any [assessed "Die Erwerbsfähigkeit des Verletzten ist aufgehoben oder gemindert" capacity,
      assessed "Die Bedürfnisse des Verletzten haben sich erhöht" increased],form.qualifies]
  | .funeralCosts bearsCosts => .all [r.fatal,
    assessed "Gerade der Anspruchsteller ist zur Tragung der Bestattungskosten verpflichtet" bearsCosts]
  | .lostLegalSupport stood duty lost extent form => .all [r.fatal,stood.qualifies,
    assessed "Im Zeitpunkt der Verletzung bestand gegenüber dem Dritten eine gesetzliche Unterhaltspflicht oder die Aussicht darauf" duty,
    assessed "Das Recht auf Unterhalt ist infolge der Tötung entzogen" lost,
    assessed "Ersatzumfang ist nach der mutmaßlichen Lebensdauer und der gesetzlichen Unterhaltspflicht bestimmt" extent,
    form.qualifies]
  | .bereavement closeness suffering adequate => .all [r.fatal,closeness.established,
    assessed "Der bezeichnete Hinterbliebene erleidet durch die Tötung seelisches Leid" suffering,
    assessed "Für den bezeichneten Hinterbliebenen ist eine angemessene Geldentschädigung bestimmt" adequate]
  | .lostLegalServices place legal lost form => .all [r.physicalHarm,
    .check "Die entgehenden Dienste betreffen Hauswesen oder Gewerbe des Dritten" (place != .other),
    assessed "Verletzter war dem Dritten kraft Gesetzes zu den konkret bezeichneten Diensten verpflichtet" legal,
    assessed "Diese Dienste sind dem Dritten wegen der Verletzung oder Tötung entgangen" lost,form.qualifies]

def DamageClaim.owed (q : DamageClaim) (r : InjuryFile) : Guard :=
  let caseRef := r.duty.situation.agreement.ref
  if q.key != r.key then gap damageSource "Schadensfolge gehört zu genau dieser Verletzung"
  else .all [r.correspondingLiability,
    .check "Schuldner der Ersatzpflicht und ersatzberechtigte Person sind korrekt zugeordnet"
      (q.allegedDebtor == caseRef.recipient && !q.claimant.isEmpty && q.claimant != q.allegedDebtor &&
        if q.consequence.thirdParty then q.claimant != caseRef.provider else q.claimant == caseRef.provider),
    q.conditions r]

structure ContributingFault where
  key : InjuryRef
  claimant : String
  faultOfInjuredContributedToThisLoss : Evidence := .unknown
  effectOfContributionLegallyAssessed : Evidence := .unknown
  deriving Repr

def ContributingFault.applies (m : ContributingFault) (q : DamageClaim) (r : InjuryFile) : Guard :=
  if m.key != r.key || m.claimant != q.claimant then
    gap damageSource "Mitverschulden betrifft den konkreten Schaden dieses Dritten"
  else .all [q.owed r,.check "Drittanspruch fällt unter § 844 oder § 845" q.consequence.thirdParty,
    fact damageSource "Der Verletzte hat den konkret bezeichneten Schaden des Dritten schuldhaft mitverursacht"
      m.faultOfInjuredContributedToThisLoss,
    fact damageSource "Die Wirkung dieses Mitverschuldens ist nach § 254 im Einzelfall berücksichtigt"
      m.effectOfContributionLegallyAssessed]

inductive ProtectedDuty where
  | illnessCare617 | workplace618 | household618 | other | unknown | disputed
  deriving Repr

def ProtectedDuty.covered : ProtectedDuty → Guard
  | .illnessCare617 | .workplace618 | .household618 => .top
  | .other => .bottom
  | .unknown => gap mandatorySource "Die Klausel betrifft eine Dienstpflicht nach § 617 oder § 618"
  | .disputed => fact mandatorySource "Zuordnung der betroffenen Pflicht zu § 617 oder § 618 ist streitig" .disputed

inductive ClauseEffect where
  | waiver | limitation | other | unknown | disputed
  deriving Repr

structure CareClause where
  ref : ServiceRef
  agreement : Observation
  target : ProtectedDuty
  effect : ClauseEffect
  agreedInAdvanceForThisDuty : Evidence := .unknown
  deriving Repr

def CareClause.precluded (c : CareClause) (a : ServiceAgreement) : Guard :=
  a.inCase c.ref mandatorySource (.all [
    c.agreement.seen a.asOf "Vertragliche Abrede ist geschlossen" [mandatorySource],
    c.target.covered,
    fact mandatorySource "Klausel ist im Voraus in Bezug auf die geschützte Pflicht vereinbart" c.agreedInAdvanceForThisDuty,
    match c.effect with
    | .waiver | .limitation => .top
    | .other => .bottom
    | .unknown => gap mandatorySource "Vertragliche Aufhebung oder Beschränkung genau dieser Fürsorgepflicht"
    | .disputed => fact mandatorySource "Wirkung der Vertragsklausel ist streitig" .disputed])

def protectionFindings (p : ProtectionFile) : List (Branch String) :=
  let a := p.situation.agreement
  let emit := fun id label g => Branch.mk ("service-protection-" ++ id) [p.source]
    (a.ref.subject ++ " · " ++ p.situation.key.question) label g
    (if g.established then p.situation.assessed.when?.bind (·.tick?) else none)
  [emit "duty" "Die konkret geprüfte Vorkehrung ist als Schutzmaßnahme geschuldet." p.owed,
   emit "breach" "Die konkret geschuldete Vorkehrung wurde unterlassen oder mangelhaft umgesetzt." p.breached]

def damageFindings (r : InjuryFile) (q : DamageClaim) (m : ContributingFault) : List (Branch String) :=
  let a := r.duty.situation.agreement
  let emit := fun id label g => Branch.mk ("service-protection-" ++ id) [damageSource]
    (a.ref.subject ++ " · " ++ r.key.incident ++ " · " ++ q.claimant) label g
    (if g.established then r.injuryAt.when?.bind (·.tick?) else none)
  [emit "corresponding-damages" "Bei der belegten Ersatzpflicht für die Verletzung des Lebens- oder Gesundheitsschutzes gelten §§ 842 bis 846 entsprechend."
    r.correspondingLiability,
   emit "specific-damages" (s!"Für die konkret bezeichnete Schadensfolge besteht Ersatz in entsprechender Anwendung von {q.consequence.citation}.")
    (q.owed r),
   emit "contributory-fault" "Bei diesem Ersatzanspruch des Dritten ist das Mitverschulden des Verletzten nach § 254 zu berücksichtigen."
    (m.applies q r)]

def clauseFinding (c : CareClause) (a : ServiceAgreement) : Branch String :=
  let guard := c.precluded a
  ⟨"service-protection-advance-clause",[mandatorySource],a.ref.subject,
    "Die vorgeschaltete vertragliche Aufhebung oder Beschränkung der bezeichneten Pflicht ist unwirksam.",guard,
    if guard.established then c.agreement.when?.bind (·.tick?) else none⟩

namespace Examples

open ServiceIllnessCare.Examples (contract day ref)

private def time : DutyTime := ⟨contract,⟨ref,"Arbeit an der Hebebühne B6"⟩,.occurred (day 2 11),.yes⟩
private def workplace : WorkplaceProtection := ⟨time,.facility .installation .yes,.yes,.yes,.yes,.no⟩
private def directed : WorkplaceProtection := {workplace with work := .services .no .yes}
private def house : HouseholdProtection := ⟨time,⟨ref,time.assessed,.yes⟩,.restHours,.religion,.yes,.no⟩
private def harm : InjuryFile := ⟨.workplace workplace,⟨time.key,"Verletzung B8"⟩,.occurred (day 2 12),.bodilyOrHealth,.yes,.yes⟩
private def religious := {harm with duty := .household house}
private def death : InjuryFile := {harm with kind := .fatal (.occurred (day 2 18)) .yes}
private def worker : DamageClaim := ⟨harm.key,ref.provider,ref.recipient,.earningOrAdvancement .yes⟩
private def pension := {worker with consequence := .periodicPersonal .yes .no (.annuity .yes)}
private def capital := {worker with consequence := .periodicPersonal .yes .no (.capital .no)}
private def third : DamageClaim := ⟨harm.key,"Tariq",ref.recipient,.funeralCosts .yes⟩
private def support := {third with consequence := .lostLegalSupport (.conceivedBeforeInjury .yes) .yes .yes .yes (.annuity .yes)}
private def solace := {third with consequence := .bereavement ⟨.child,.yes,.unknown,.no⟩ .yes .yes}
private def services := {third with consequence := .lostLegalServices .business .yes .yes (.annuity .yes)}
private def fault : ContributingFault := ⟨harm.key,third.claimant,.yes,.yes⟩
private def clause : CareClause := ⟨ref,.occurred (day 1 2),.illnessCare617,.limitation,.yes⟩
private def openBy (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 12500000
set_option maxRecDepth 8192

theorem safety_obligations_separate_workplace_duties_from_household_protection :
    workplace.owed.established = true ∧ directed.owed.established = true ∧ house.owed.established = true ∧
    {workplace with work := .facility .equipment .no}.owed.established false = true ∧
    {workplace with protectionFeasibleByNatureOfWork := .no}.owed.established false = true ∧
    {house with admission := {house.admission with admittedToHouseholdOfRecipient := .no}}.owed.established false = true ∧
    {house with aspect := .other}.owed.established false = true ∧
    religious.correspondingLiability.established false = true ∧
    {religious with duty := .household {house with interest := .health}}.correspondingLiability.established = true := by decide

theorem personal_damages_require_causation_and_the_correct_statutory_route :
    harm.correspondingLiability.established = true ∧ (worker.owed harm).established = true ∧
    (pension.owed harm).established = true ∧ (capital.owed harm).established false = true ∧
    ({capital with consequence := .periodicPersonal .yes .no (.capital .yes)}.owed harm).established = true ∧
    ({worker with claimant := third.claimant}.owed harm).established false = true ∧
    {harm with injuryCausedByThisBreach := .no}.correspondingLiability.established false = true ∧
    openBy {harm with responsibilityUnderApplicableDamagesRules := .unknown}.correspondingLiability = true := by decide

theorem statutory_third_party_losses_attach_to_the_correct_claimant_and_death_or_injury :
    (third.owed death).established = true ∧ (third.owed harm).established false = true ∧
    (support.owed death).established = true ∧
    ({support with consequence := .lostLegalSupport .notConceivedAtInjury .yes .yes .yes (.annuity .yes)}.owed death).established false = true ∧
    (solace.owed death).established = true ∧
    ({solace with consequence := .bereavement ⟨.child,.yes,.no,.yes⟩ .yes .yes}.owed death).established false = true ∧
    (services.owed harm).established = true ∧
    ({services with consequence := .lostLegalServices .business .no .yes (.annuity .yes)}.owed harm).established false = true ∧
    (fault.applies third death).established = true ∧ (fault.applies worker harm).established = false := by decide

theorem advance_clauses_cover_protected_duties_only :
    (clause.precluded contract).established = true ∧
    ({clause with target := .workplace618,effect := .waiver}.precluded contract).established = true ∧
    ({clause with target := .household618}.precluded contract).established = true ∧
    ({clause with target := .other}.precluded contract).established false = true ∧
    ({clause with agreedInAdvanceForThisDuty := .no}.precluded contract).established false = true ∧
    openBy ({clause with agreedInAdvanceForThisDuty := .unknown}.precluded contract) = true := by decide

private def row (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"SP-" ++ id,description,findings,contract.asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  row "SCHUTZ-VOR-LEBENSGEFAHR" "Die Dienstberechtigte hatte eine Hebebühne mit technisch möglichem Schutz einzurichten und zu unterhalten." (protectionFindings (.workplace workplace)),
  row "GELEITETE-DIENSTE" "Die Dienstleistung erfolgt unter der Leitung der Dienstberechtigten. Eine mögliche Schutzregelung fehlt." (protectionFindings (.workplace directed)),
  row "MASSNAHME-UNMOEGLICH" "Die fragliche Vorkehrung ist nach der Natur der Dienstleistung unmöglich."
    (protectionFindings (.workplace {workplace with protectionFeasibleByNatureOfWork := .no})),
  row "HAUSGEMEINSCHAFT-RELIGION" "Die Dienstverpflichtete lebt im Haushalt. Die betrieblich geregelte Erholungszeit erfordert Rücksicht auf ihre Religion."
    (protectionFindings (.household house) ++ damageFindings religious worker fault),
  row "HAUSGEMEINSCHAFT-FEHLT" "Eine Aufnahme in die häusliche Gemeinschaft ist für die Regelung der Erholungszeit nicht gegeben."
    (protectionFindings (.household {house with admission := {house.admission with admittedToHouseholdOfRecipient := .no}})),
  row "ERWERBSNACHTEIL" "Die festgestellte Gesundheitsverletzung mindert den Erwerb der Dienstverpflichteten." (damageFindings harm worker fault),
  row "GELDRENTE" "Die Gesundheitsverletzung hat die Erwerbsfähigkeit gemindert. Die Geldrente ist geprüft." (damageFindings harm pension fault),
  row "KEIN-WICHTIGER-GRUND-FUER-KAPITAL" "Der Verletzte verlangt Kapitalersatz. Ein wichtiger Grund fehlt." (damageFindings harm capital fault),
  row "BESTATTUNG-UND-MITVERSCHULDEN" "Die Ersatzpflicht aus der Tötung und die Pflicht des Dritten zur Tragung der Bestattungskosten stehen fest. Mitverschulden bei diesem Schaden ist belegt."
    (damageFindings death third fault),
  row "UNTERHALT-BEREITS-GEZEUGT" "Der Anspruchsteller war bei Verletzung bereits gezeugt. Das gesetzliche Unterhaltsrecht geht infolge der Tötung verloren."
    (damageFindings death support {fault with faultOfInjuredContributedToThisLoss := .no}),
  row "HINTERBLIEBENENGELD-KIND" "Der Hinterbliebene ist das Kind der Verstorbenen. Die unerschütterte Nähevermutung und das seelische Leid tragen die Geldentschädigung."
    (damageFindings death solace fault),
  row "DIENSTE-AUS-GESETZ" "Der Verletzte hätte für das Gewerbe des Dritten kraft Gesetzes Dienste leisten müssen. Wegen der Verletzung entgehen diese Dienste."
    (damageFindings harm services fault),
  row "VORSORGE-IM-VORAUS-EINGESCHRAENKT" "Der Dienstvertrag beschränkt die spätere gesetzliche Krankenfürsorge im Voraus."
    [clauseFinding clause contract],
  row "SPAETERE-ABREDE" "Die Vereinbarung über die bezeichnete Pflicht wurde nach dem maßgeblichen Ereignis geschlossen."
    [clauseFinding {clause with agreement := .occurred (day 2 16),agreedInAdvanceForThisDuty := .no} contract]]

end Examples

def package : Package := ⟨"service-protection","Schutzpflichten und Unabdingbarkeit nach §§ 618 und 619 BGB",Examples.cases⟩

end GermanLegalLean.BGB.ServiceProtection
