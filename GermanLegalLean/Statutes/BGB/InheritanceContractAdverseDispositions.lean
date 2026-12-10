import GermanLegalLean.Statutes.BGB.InheritanceContractRightLimits
import GermanLegalLean.Statutes.BGB.GiftAgreementAndForm

namespace GermanLegalLean.BGB.InheritanceContractAdverseDispositions

open InheritanceContractChallenge (strictlyAfter)
open InheritanceContractDispositions (ReviewedContract)
open PerformanceBreach (Occurrence)

abbrev recaptureSource := "bgb.2287.1.1.contractual-heir-may-claim-restitution-of-prejudicial-gift"
abbrev limitationSource := "bgb.2287.2.1.limitation-begins-at-opening-of-succession"
abbrev damageSource := "bgb.2288.1.1.value-replaces-damaged-removed-or-destroyed-object-to-extent-of-inability"
abbrev procurementSource := "bgb.2288.2.1.heir-must-procure-disposed-object-or-remove-encumbrance"
abbrev equivalentSource := "bgb.2288.2.1.corresponding-value-payment-under-section-2170-two"
abbrev subsidiarySource := "bgb.2288.2.2.subsidiary-restitution-from-donee-for-gratuitous-transfer-or-encumbrance"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def emit (id subject outcome source : String) (guard : Guard) (t : Option Tick := none) : Branch String :=
  ⟨id,[source],subject,outcome,guard,if guard.established then t else none⟩

structure Opening where
  agreement : ReviewedContract
  disposition : InheritanceContractDispositions.Disposition
  testatorsDeath : Occurrence
  estate : String
  beneficiary : String
  acquisitionForThisBeneficiaryEstablished : Evidence := .unknown
  deriving Repr

def Opening.bound (o : Opening) (source : String) : Guard :=
  let c := o.agreement.document
  .all [o.disposition.contractual o.agreement source,
    .check "Erblasser, Nachlass und vertragsmäßig bedachte Person sind bezeichnet"
      (!o.beneficiary.isEmpty && !o.estate.isEmpty && o.beneficiary != o.disposition.declarant && !o.testatorsDeath.name.isEmpty),
    o.testatorsDeath.observed c.asOf "Erbfall durch den tatsächlichen Tod des bezeichneten Erblassers" [source],
    if o.testatorsDeath.established == .yes && c.concluded.established == .yes &&
        (o.testatorsDeath.name == c.concluded.name || o.testatorsDeath.atTime < c.concluded.atTime) then
      fact source "Die Belege für Errichtung und Tod widersprechen sich bei Ereigniskennung oder Reihenfolge" .disputed
    else strictlyAfter o.testatorsDeath.atTime c.concluded.atTime source,
    fact source "Der bezeichneten Person ist ihre konkrete Rechtsposition aus diesem Erbvertrag im geprüften Erbfall angefallen"
      o.acquisitionForThisBeneficiaryEstablished]

def Opening.contractualHeir (o : Opening) : Guard := .all [o.bound recaptureSource,
  match o.disposition.kind with
  | .heirAppointment => .top
  | .unknown => gap recaptureSource "Die bezeichnete Person ist als Vertragserbe eingesetzt"
  | .disputed => fact recaptureSource "Erbeinsetzung aus dieser Verfügung ist streitig" .disputed
  | _ => .bottom]

structure Act where
  contract : String
  testator : String
  asset : String
  occurrence : Occurrence
  intendedToDisadvantageThisProtectedPosition : Evidence := .unknown
  legallyConcernsThisClauseAndBeneficiary : Evidence := .unknown
  deriving Repr

def Act.harmful (a : Act) (o : Opening) (source : String) : Guard :=
  let c := o.agreement.document
  .all [.check "Lebzeitige Handlung, betroffener Vermögensgegenstand und Erblasser sind derselben Vertragslage zugeordnet"
    (a.contract == c.id && a.testator == o.disposition.declarant && !a.asset.isEmpty && !a.occurrence.name.isEmpty),
    a.occurrence.observed c.asOf "Konkrete Handlung des Erblassers ist tatsächlich festgestellt" [source],
    if (a.occurrence.name == c.concluded.name || a.occurrence.name == o.testatorsDeath.name) && a.occurrence.established == .yes then
      fact source "Die lebzeitige Handlung trägt dieselbe Kennung wie ein davon getrenntes Ereignis" .disputed
    else .top,
    strictlyAfter a.occurrence.atTime c.concluded.atTime source,
    strictlyAfter o.testatorsDeath.atTime a.occurrence.atTime source,
    fact source "Diese konkrete Handlung ist der beeinträchtigten Vertragsklausel und der geschützten Rechtsstellung zugeordnet"
      a.legallyConcernsThisClauseAndBeneficiary,
    fact source "Für diese Handlung ist die gesetzlich bezeichnete Beeinträchtigungsabsicht fachlich beurteilt"
      a.intendedToDisadvantageThisProtectedPosition]

structure DeemedAcceptance where
  invitation : GiftAgreementAndForm.AcceptanceInvitation
  responses : GiftAgreementAndForm.RefusalFile
  deriving Repr

structure Donation where
  review : GiftAgreementAndForm.Review
  transfer : GiftAgreementAndForm.Transfer
  agreement : GiftAgreementAndForm.GratuityAgreement
  affectedAsset : String
  benefitIsThisTransferOrEncumbrance : Evidence := .unknown
  otherLegalRequirementsForThisGift : Evidence := .unknown
  acceptanceBySilence : Option DeemedAcceptance := none
  deriving Repr

def Donation.giftAccepted (d : Donation) (o : Opening) (source : String) : Guard :=
  let agreed := d.transfer.giftByAgreement d.review d.agreement
  let silence := match d.acceptanceBySilence with
    | some file => .all [file.invitation.deemedAccepted d.transfer file.responses d.review,
        match file.invitation.firstAfter.bind (·.tick?) with
        | some endAt => strictlyAfter o.testatorsDeath.atTime endAt source
        | none => gap source "Eintritt der gesetzlichen Annahmefiktion ist dem Erbfall vorher zeitlich zugeordnet"]
    | none => .all [d.transfer.mayRequestAcceptance d.review,
        gap source "Eine Annahmefiktion nach § 516 Absatz 2 ist anhand der konkreten Aufforderung und Frist belegt"]
  if agreed.gaps.any (·.evidence == .disputed) then agreed else .any [agreed,silence]

def Donation.establishedFor (d : Donation) (a : Act) (o : Opening) (source : String) : Guard := .all [
  .check "Erblasser, Zuwendung, konkrete Handlung und Empfänger sind derselben Schenkungsakte zugeordnet"
    (d.review.ref.donor == a.testator && d.affectedAsset == a.asset && d.review.ref.transaction == a.occurrence.name &&
      d.review.asOf.tick? == some o.agreement.document.asOf),
  (match d.transfer.effected.when?.bind (·.tick?) with
   | some t => .check "Das bewirkte Geschenk ist genau der lebzeitigen Handlung zeitlich zugeordnet" (t == a.occurrence.atTime)
   | none => gap source "Zeitpunkt des bewirkten Geschenks ist für die bezeichnete Handlung festgestellt"),
  d.giftAccepted o source,
  fact source "Der geschenkte Vorteil ist genau die bezeichnete Übertragung oder Belastung des betroffenen Gegenstands"
    d.benefitIsThisTransferOrEncumbrance,
  fact source "Die rechtliche Wirksamkeit der konkret geprüften Schenkung ist im Übrigen festgestellt"
    d.otherLegalRequirementsForThisGift]

structure HeirRecovery where
  opening : Opening
  act : Act
  donation : Donation
  deriving Repr

def HeirRecovery.rightToRestitution (r : HeirRecovery) : Guard := .all [
  r.opening.contractualHeir,r.act.harmful r.opening recaptureSource,r.donation.establishedFor r.act r.opening recaptureSource]

def HeirRecovery.limitationStart (r : HeirRecovery) : Guard := r.rightToRestitution

def HeirRecovery.findings (r : HeirRecovery) : List (Branch String) :=
  let subject := r.opening.estate ++ " · " ++ r.opening.beneficiary ++ " · " ++ r.act.asset ++ " · " ++ r.donation.review.ref.donee
  let t := some r.opening.testatorsDeath.atTime
  [emit "2287-contractual-heir-may-demand-restitution-from-the-identified-donee" subject
    "Dem Vertragserben steht wegen der konkret beeinträchtigenden Schenkung ein Herausgabeanspruch gegen den Beschenkten nach den Regeln der ungerechtfertigten Bereicherung zu."
    recaptureSource r.rightToRestitution t,
   emit "2287-limitation-starts-on-the-actual-opening-of-succession" subject
    "Für diesen Herausgabeanspruch beginnt die Verjährungsfrist beim belegten Erbfall."
    limitationSource r.limitationStart t]

structure LegacyObject where
  opening : Opening
  asset : String
  affectedExtent : String
  heir : String
  itemAndExtentBelongToThisLegacy : Evidence := .unknown
  heirIsObligedForThisLegacy : Evidence := .unknown
  deriving Repr

def LegacyObject.bound (o : LegacyObject) (source : String) : Guard := .all [o.opening.bound source,
  .check "Gegenstand, betroffener Umfang und belasteter Erbe sind bezeichnet"
    (!o.asset.isEmpty && !o.affectedExtent.isEmpty && !o.heir.isEmpty && o.heir != o.opening.disposition.declarant),
  match o.opening.disposition.kind with
  | .legacy => .top
  | .unknown => gap source "Art der bezeichneten Vertragsklausel als Vermächtnis ist festgestellt"
  | .disputed => fact source "Art des konkreten Vermächtnisses ist streitig" .disputed
  | _ => .bottom,
  fact source "Gegenstand und betroffener Ausschnitt gehören zur konkret angeordneten Vertragszuwendung"
    o.itemAndExtentBelongToThisLegacy,
  fact source "Der bezeichnete Erbe ist für dieses Vermächtnis im geprüften Umfang verpflichtet" o.heirIsObligedForThisLegacy]

def LegacyObject.subject (o : LegacyObject) : String :=
  o.opening.disposition.clause ++ " · " ++ o.asset ++ " · " ++ o.affectedExtent ++ " · " ++ o.opening.beneficiary

inductive InterferenceKind where
  | destroyed | removed | damaged | alienated | encumbered
  | unknown | disputed
  deriving BEq, Repr

def InterferenceKind.physical : InterferenceKind → Guard
  | .destroyed | .removed | .damaged => .top
  | .alienated | .encumbered => .bottom
  | .unknown => gap damageSource "Ob und wie der Vermächtnisgegenstand tatsächlich beschädigt, zerstört oder beiseite geschafft wurde"
  | .disputed => fact damageSource "Art des tatsächlichen Eingriffs am Vermächtnisgegenstand ist streitig" .disputed

def InterferenceKind.juridical : InterferenceKind → Guard
  | .alienated | .encumbered => .top
  | .destroyed | .removed | .damaged => .bottom
  | .unknown => gap procurementSource "Veräußerung oder Belastung gerade des zugewandten Gegenstands ist festgestellt"
  | .disputed => fact procurementSource "Veräußerung oder Belastung des Gegenstands ist streitig" .disputed

structure Interference where
  object : LegacyObject
  acted : Act
  kind : InterferenceKind
  causedHeirsInabilityToPerformInThisExtent : Evidence := .unknown
  deriving Repr

def Interference.common (i : Interference) (source : String) : Guard := .all [i.object.bound source,
  .check "Beeinträchtigende Handlung betrifft genau den im Vermächtnis bezeichneten Gegenstand" (i.acted.asset == i.object.asset),
  i.acted.harmful i.object.opening source]

def Interference.valueReplacesObject (i : Interference) : Guard := .all [
  i.common damageSource,i.kind.physical,fact damageSource
    "Gerade dieser reale Eingriff nimmt dem Erben im bezeichneten Umfang die Möglichkeit, die geschuldete Leistung zu erbringen"
    i.causedHeirsInabilityToPerformInThisExtent]

def Interference.owesProcurementOrRemoval (i : Interference) : Guard := .all [i.common procurementSource,i.kind.juridical]

structure RemedyAbility where
  heir : String
  asset : String
  affectedExtent : String
  reference : Tick
  canPerform : Evidence := .unknown
  onlyWithDisproportionateExpense : Evidence := .unknown
  act : String
  performedAt : Tick
  kind : InterferenceKind
  deriving Repr

def RemedyAbility.capacity (p : RemedyAbility) (i : Interference) : Guard :=
  let o := i.object
  if p.heir != o.heir || p.asset != o.asset || p.affectedExtent != o.affectedExtent ||
      p.reference != o.opening.agreement.document.asOf || p.act != i.acted.occurrence.name ||
      p.performedAt != i.acted.occurrence.atTime || p.kind != i.kind then
    gap equivalentSource "Möglichkeit der Leistung für diesen Erben, genau diese Veräußerung oder Belastung, den Ausschnitt und den Prüfzeitpunkt"
  else if p.canPerform == .no && p.onlyWithDisproportionateExpense == .yes then
    fact equivalentSource "Die Leistung ist gleichzeitig als unmöglich und mit hohem Aufwand möglich belegt" .disputed
  else fact equivalentSource "Die konkret geschuldete Verschaffung oder Lastenfreistellung ist möglich" p.canPerform

def Interference.mustPayValue (i : Interference) (p : RemedyAbility) : Guard := .all [
  i.owesProcurementOrRemoval,.deny (p.capacity i)]

def Interference.mayPayValueInDischarge (i : Interference) (p : RemedyAbility) : Guard := .all [
  i.owesProcurementOrRemoval,p.capacity i,
  fact equivalentSource "Verschaffung oder Freistellung wäre nur mit unverhältnismäßigem Aufwand möglich"
    p.onlyWithDisproportionateExpense]

def Interference.currentSpecificDuty (i : Interference) (p : Option RemedyAbility) : Guard := .all [
  i.owesProcurementOrRemoval,p.elim (gap equivalentSource "Derzeitige Möglichkeit der konkret geschuldeten Naturalleistung ist geklärt")
    (·.capacity i)]

structure SubsidiaryRemedy where
  donation : Donation
  heir : String
  asset : String
  remainingExtent : String
  atReview : Tick
  thisReplacementCannotBeObtainedFromHeir : Evidence := .unknown
  deriving Repr

def Interference.restitutionFromDonee (i : Interference) (r : SubsidiaryRemedy) : Guard := .all [
  i.owesProcurementOrRemoval,r.donation.establishedFor i.acted i.object.opening subsidiarySource,
  .check "Geschenk, Erbe und noch ungedeckter Teil betreffen denselben geprüften Gegenstand und Bezugspunkt"
    (r.heir == i.object.heir && r.asset == i.object.asset && r.remainingExtent == i.object.affectedExtent &&
      r.atReview == i.object.opening.agreement.document.asOf),
  fact subsidiarySource "Der oder die Bedachte kann den bezeichneten Ersatz in genau diesem Umfang nicht vom Erben erhalten"
    r.thisReplacementCannotBeObtainedFromHeir]

def Interference.findings (i : Interference) (p : Option RemedyAbility) (r : Option SubsidiaryRemedy) : List (Branch String) :=
  let subject := i.object.subject
  let obligated := subject ++ " · Erbe " ++ i.object.heir
  let t := some i.object.opening.testatorsDeath.atTime
  [emit "2288-value-stands-in-place-of-the-object-to-the-extent-that-damage-prevents-performance" obligated
    "Der Wert tritt im geprüften Umfang an die Stelle des Gegenstands, soweit die konkrete Handlung die Leistung durch den Erben verhindert."
    damageSource i.valueReplacesObject t,
   emit "2288-individual-procurement-or-discharge-has-a-statutory-basis" obligated
    (match i.kind with
     | .alienated => "Die Veräußerung begründet dem Grunde nach eine Verschaffungspflicht des Erben für den Bedachten."
     | .encumbered => "Die Belastung begründet dem Grunde nach eine Pflicht des Erben zur Freistellung für den Bedachten."
     | _ => "Eine erfasste Veräußerung oder Belastung begründet dem Grunde nach die entsprechende Pflicht des Erben.")
    procurementSource i.owesProcurementOrRemoval t,
   emit "2288-heir-must-procure-the-object-or-remove-the-encumbrance" obligated
    (match i.kind with
     | .alienated => "Der Erbe muss den veräußerten Gegenstand für den Bedachten verschaffen. Die konkret geschuldete Naturalleistung ist möglich."
     | .encumbered => "Der Erbe muss die bezeichnete Belastung für den Bedachten beseitigen. Diese Leistung ist möglich."
     | _ => "Die konkret geprüfte Naturalleistung ist geschuldet und möglich.")
    procurementSource (i.currentSpecificDuty p),
   emit "2288-heir-must-pay-value-when-specific-performance-is-impossible" obligated
    "Der Erbe muss wegen Unmöglichkeit der konkret geschuldeten Leistung nach dem entsprechend angewandten § 2170 Absatz 2 den Wert entrichten."
    equivalentSource (p.elim (.all [i.owesProcurementOrRemoval,gap equivalentSource "Möglichkeit der konkret geschuldeten Leistung ist festgestellt"])
      i.mustPayValue),
   emit "2288-heir-can-discharge-with-value-if-cost-is-disproportionate" obligated
    "Der Erbe darf sich im geprüften Fall durch Entrichtung des Werts befreien, weil die Leistung nur mit unverhältnismäßigem Aufwand möglich ist."
    equivalentSource (p.elim (.all [i.owesProcurementOrRemoval,gap equivalentSource "Verhältnismäßigkeit des konkreten Leistungsaufwands ist beurteilt"])
      i.mayPayValueInDischarge),
   emit "2288-legatee-has-subsidiary-restitution-against-the-identified-donee"
    (subject ++ " · Beschenkter " ++ (r.map (·.donation.review.ref.donee)).getD "noch offen")
    "Im Umfang des vom Erben nicht erlangbaren Ersatzes steht dem Bedachten der Herausgabeanspruch nach § 2287 gegen den konkret Beschenkten zu."
    subsidiarySource (r.elim (.all [i.owesProcurementOrRemoval,gap subsidiarySource "Schenkung und fehlende Erlangbarkeit vom Erben sind geprüft"])
      i.restitutionFromDonee)]

namespace Examples

open InheritanceContractChallenge.Examples (syntheticAttempt)
open InheritanceContractRightLimits (LifetimeTransaction)
open AvoidanceGrounds (Moment)

private def day (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Deadlines.Date :=
  Std.Time.PlainDate.ofYearMonthDayClip 2026 m d
private def moment (date : Deadlines.Date) : Moment := ⟨date,43200⟩
private def time (date : Deadlines.Date) : Tick := (moment date).tick?.getD 0
private def testCase := syntheticAttempt (time (day 1 20)) (time (day 3 5)) (time (day 3 6)) (time (day 9 1))
private def m := testCase.matter
private def death : Occurrence := ⟨"Erbfall E68",time (day 8 30),.yes⟩
private def asset := "Werkstattgrundstück H80"
private def performed := time (day 6 15)
private def act : Act := ⟨m.agreement.document.id,m.testator,asset,⟨"Übertragung U28",performed,.yes⟩,.yes,.yes⟩
private def gift (interest : String) : Donation :=
  let ref : GiftAgreementAndForm.GiftRef := ⟨act.occurrence.name,act.testator,"Olaf Brandt",interest⟩
  ⟨⟨ref,moment (day 9 1),.yes⟩,⟨ref,.occurred (moment (day 6 15)),.yes,.yes,.yes,.no⟩,
    ⟨ref,.occurred (moment (day 5 31)),.yes⟩,asset,.yes,.yes,none⟩
private def silentGift : Donation :=
  let donation := gift asset
  let ref := donation.review.ref
  let invitation : GiftAgreementAndForm.AcceptanceInvitation := ⟨ref,"Aufforderung zur Annahme M14",ref.donor,ref.donee,
    .occurred (moment (day 6 16)),.yes,.yes,.yes,some (moment (day 6 28))⟩
  let file : GiftAgreementAndForm.RefusalFile := ⟨ref,[],.occurred (moment (day 6 29)),.yes⟩
  { donation with
    transfer.withoutPriorDoneeWill := .yes
    agreement.mutualAgreementToGiveThisBenefitWithoutConsideration := .no
    acceptanceBySilence := some ⟨invitation,file⟩ }
private def heirOpening : Opening := ⟨m.agreement,{m.disposition with clause := "Vertragserbeinsetzung",kind := .heirAppointment},
  death,"Bürener Nachlass E68","Lara Brandt",.yes⟩
private def recovery : HeirRecovery := ⟨heirOpening,act,gift asset⟩
private def livingPower : LifetimeTransaction := ⟨m.agreement,.first,act.testator,"Olaf Brandt",asset,
  act.occurrence,.transferOfAsset,.yes,.yes⟩
private def legacyOpening : Opening := {heirOpening with disposition := {m.disposition with clause := "Vermächtnisgrundstück"},beneficiary := "Iris Behr"}
private def object : LegacyObject := ⟨legacyOpening,asset,"Schriftlich konkret bezeichnete Teilfläche",heirOpening.beneficiary,.yes,.yes⟩
private def damage : Interference := ⟨object,{act with occurrence.name := "Beschädigung der Werkstatt W53"},.damaged,.yes⟩
private def alienated : Interference := ⟨object,act,.alienated,.unknown⟩
private def encumbered : Interference := {alienated with kind := .encumbered}
private def unsuitable : RemedyAbility :=
  ⟨object.heir,asset,object.affectedExtent,m.asOf,.no,.no,act.occurrence.name,act.occurrence.atTime,.alienated⟩
private def expensive : RemedyAbility := {
  unsuitable with
  canPerform := .yes
  onlyWithDisproportionateExpense := .yes
  kind := .encumbered }
private def impediment : SubsidiaryRemedy := ⟨gift asset,object.heir,asset,object.affectedExtent,m.asOf,.yes⟩
private def giftViaBurden : SubsidiaryRemedy := {impediment with donation := gift "Schenkung des Nutzungsrechts am Grundstück"}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 24000
set_option maxHeartbeats 54000000

theorem later_restitution_does_not_negate_the_specific_lifetime_power_and_the_clock_starts_on_death :
    livingPower.freedom.established && recovery.rightToRestitution.established && recovery.limitationStart.established &&
    recovery.findings.any (fun f => f.id == "2287-limitation-starts-on-the-actual-opening-of-succession" &&
      f.guard.established && f.eventAt == some death.atTime && f.eventAt != some performed) &&
    ({recovery with donation.agreement.mutualAgreementToGiveThisBenefitWithoutConsideration := .no}.rightToRestitution).established false &&
    ({recovery with opening.acquisitionForThisBeneficiaryEstablished := .no}.rightToRestitution).established false &&
    ({recovery with donation := silentGift}.rightToRestitution).established &&
    openGuard ({recovery with donation := {silentGift with acceptanceBySilence := none}}.rightToRestitution) &&
    openGuard ({recovery with act.intendedToDisadvantageThisProtectedPosition := .unknown}.rightToRestitution) := by decide

theorem physical_interference_replaces_only_the_part_the_heir_cannot_perform_due_to_that_act :
    damage.valueReplacesObject.established &&
    ({damage with kind := .destroyed}.valueReplacesObject).established &&
    ({damage with kind := .removed}.valueReplacesObject).established &&
    ({damage with causedHeirsInabilityToPerformInThisExtent := .no}.valueReplacesObject).established false &&
    ({damage with acted.asset := "Anderes Grundstück"}.valueReplacesObject).established false &&
    damage.owesProcurementOrRemoval.established false && alienated.valueReplacesObject.established false := by decide

theorem procurement_release_from_a_burden_and_payment_by_value_depend_on_the_assessed_ability :
    alienated.owesProcurementOrRemoval.established && encumbered.owesProcurementOrRemoval.established &&
    (alienated.mustPayValue unsuitable).established && (alienated.mayPayValueInDischarge unsuitable).established false &&
    (alienated.currentSpecificDuty (some unsuitable)).established false && (encumbered.currentSpecificDuty (some expensive)).established &&
    (encumbered.mayPayValueInDischarge expensive).established && (encumbered.mustPayValue expensive).established false &&
    openGuard (encumbered.mustPayValue {unsuitable with heir := "Anderer Erbe"}) &&
    openGuard (encumbered.mustPayValue unsuitable) &&
    openGuard ({alienated with acted.occurrence.name := "Andere Veräußerung"}.mustPayValue unsuitable) &&
    disputed (alienated.mustPayValue {unsuitable with onlyWithDisproportionateExpense := .yes}) := by decide

theorem subsidiary_restitution_requires_both_the_gratuitous_act_and_the_unrecoverable_extent :
    (alienated.restitutionFromDonee impediment).established && (encumbered.restitutionFromDonee giftViaBurden).established &&
    (alienated.restitutionFromDonee {impediment with thisReplacementCannotBeObtainedFromHeir := .no}).established false &&
    (alienated.restitutionFromDonee {impediment with remainingExtent := "Nicht gleicher Leistungsumfang"}).established false &&
    openGuard (alienated.restitutionFromDonee {impediment with thisReplacementCannotBeObtainedFromHeir := .unknown}) &&
    (alienated.restitutionFromDonee {impediment with donation.agreement.mutualAgreementToGiveThisBenefitWithoutConsideration := .no}).established false := by decide

private def row (id description : String) (results : List (Branch String)) : PackageCase :=
  ⟨"ICE-" ++ id,description,results,some m.asOf,[],
    ["Geprüft werden der Anspruchsgrund und der bezeichnete Ausschnitt. Höhe, tatsächlicher Bestand der Bereicherung und Zahlung werden eigens geprüft."]⟩

def cases : List PackageCase := [
  row "GIFT-TO-PREJUDICE-HEIR" "Das Grundstück wird nach dem Erbvertrag unentgeltlich übertragen. Der Vertragserbin fällt mit dem belegten Erbfall die Erbschaft an."
    ([livingPower.finding] ++ recovery.findings),
  row "GIFT-ACCEPTED-BY-STATUTE" "Das vor dem Erbfall übertragene Geschenk gilt nach angemessener Annahmefrist und ausgebliebener fristgerechter Ablehnung als angenommen."
    ({recovery with donation := silentGift}).findings,
  row "PAID-TRANSFER" "Die für die Vertragsposition nachteilige Übertragung des Grundstücks ist entgeltlich."
    ({recovery with donation.agreement.mutualAgreementToGiveThisBenefitWithoutConsideration := .no}).findings,
  row "NO-QUALIFYING-INTENT" "Für diese Schenkung ist die gesetzliche Beeinträchtigungsabsicht ausdrücklich verneint."
    ({recovery with act.intendedToDisadvantageThisProtectedPosition := .no}).findings,
  row "INTENT-OPEN" "Die fachliche Beurteilung der Beeinträchtigungsabsicht ist offen."
    ({recovery with act.intendedToDisadvantageThisProtectedPosition := .unknown}).findings,
  row "DAMAGE-PREVENTS-DELIVERY" "Wegen der gezielten Beschädigung kann der Erbe den Gegenstand in dem bezeichneten Umfang nicht leisten."
    (damage.findings none none),
  row "REMOVAL-LEAVES-PERFORMANCE-POSSIBLE" "Der Erblasser schafft den Gegenstand zur Beeinträchtigung beiseite. Der Erbe kann die versprochene Leistung dennoch vollständig bewirken."
    (({damage with kind := .removed,causedHeirsInabilityToPerformInThisExtent := .no}).findings none none),
  row "IMPUTABLE-TRANSFER-AND-IMPOSSIBILITY" "Nach beeinträchtigender Veräußerung kann der Erbe den zugewandten Gegenstand nicht beschaffen."
    (alienated.findings (some unsuitable) none),
  row "ENCUMBRANCE-EXCESSIVE-COST" "Der Erbe könnte das belastete Grundstück nur durch unverhältnismäßigen Aufwand lastenfrei stellen."
    (encumbered.findings (some expensive) none),
  row "ABILITY-ASSESSMENT-FOR-ANOTHER-INTERFERENCE" "Die Unmöglichkeitsakte betrifft die Veräußerung. Für die konkrete Belastung derselben Sache ist die mögliche Lastenfreistellung offen."
    (encumbered.findings (some unsuitable) none),
  row "GRATUITOUS-TRANSFER-AND-UNOBTAINABLE-REPLACEMENT" "Das Grundstück wurde schenkweise übertragen. Die genaue bezeichnete Ersatzleistung kann vom Erben nicht erlangt werden."
    (alienated.findings (some unsuitable) (some impediment)),
  row "GRATUITOUS-ENCUMBRANCE" "Die schenkweise Belastung ist dem Grundstück und dem geschenkten Nutzungsrecht zugeordnet. Ersatz ist in diesem Umfang vom Erben nicht erlangbar."
    (encumbered.findings none (some giftViaBurden)),
  row "HEIR-CAN-REPLACE" "Ersatz für die Zuwendung ist im bezeichneten Umfang vom Erben erlangbar."
    (alienated.findings none (some {impediment with thisReplacementCannotBeObtainedFromHeir := .no})),
  row "HEIR-REPLACEMENT-OPEN" "Die Erlangbarkeit des Ersatzes vom Erben steht noch nicht fest."
    (alienated.findings none (some {impediment with thisReplacementCannotBeObtainedFromHeir := .unknown}))]

end Examples

def package : Package := ⟨"inheritance-contract-adverse-dispositions",
  "Beeinträchtigende Schenkungen und Eingriffe in Vertragsvermächtnisse nach §§ 2287–2288 BGB",Examples.cases⟩

end GermanLegalLean.BGB.InheritanceContractAdverseDispositions
