import GermanLegalLean.Statutes.BGB.MortgageSpecialFormsAndGroundCharge
import GermanLegalLean.Statutes.BGB.MortgageArrearsAndDeletion

namespace GermanLegalLean.BGB.GroundChargeEffects

open AvoidanceGrounds (Moment Observation)
open MortgageEstablishmentAndScope (ActiveSecurity MortgageRef Money Rate)
open MortgageSpecialFormsAndGroundCharge (GroundCharge GroundChargeEntry)
open LandRegisterTransactions (AgreementFacts BurdensAssessment ProtectionFacts RegisterApplication RestrictionEvent)
open PerformanceBreach (Occurrence Record)

abbrev mortgageAnalogySource := "bgb.1192.1.1.apply-mortgage-rules-as-compatible-with-independent-right"
abbrev securityDefensesSource := "bgb.1192.1a.1.security-agreement-defenses-follow-ground-charge"
abbrev limitedRegisterDefenseSource := "bgb.1192.1a.1.exclude-1157-sentence-2-for-security-agreement-defenses"
abbrev residualMortgageDefensesSource := "bgb.1192.1a.2.otherwise-1157-remains-unaffected"
abbrev interestAnalogySource := "bgb.1192.2.1.mortgage-interest-rules-apply-to-ground-charge-interest"
abbrev capitalMaturitySource := "bgb.1193.1.1.capital-maturity-requires-prior-notice"
abbrev eitherMayTerminateSource := "bgb.1193.1.2.owner-or-creditor-may-give-notice"
abbrev sixMonthsSource := "bgb.1193.1.3.notice-period-six-months"
abbrev permittedDepartureSource := "bgb.1193.2.1.other-calendrical-and-maturity-terms-permitted"
abbrev mandatorySecurityMaturitySource := "bgb.1193.2.2.no-departure-for-money-claim-security"
abbrev registrySeatSource := "bgb.1194.1.default-payment-place-of-registry-seat"
abbrev agreedPaymentPlaceSource := "bgb.1194.1.different-payment-place-can-be-fixed"
abbrev bearerChargeSource := "bgb.1195.1.ground-charge-letter-may-be-issued-to-bearer"
abbrev applyBearerRulesSource := "bgb.1195.2.apply-bearer-bond-rules-to-bearer-ground-charge-letter"
abbrev initiallyOwnerSource := "bgb.1196.1.1.owner-may-be-initial-ground-charge-holder"
abbrev initiallyOwnerCreationSource := "bgb.1196.2.1.owner-declaration-to-office-and-register-entry"
abbrev initiallyOwnerProtectionSource := "bgb.1196.2.1.878-protects-owner-establishment"
abbrev ownerDeletionOnlyAfterOutsideHoldingSource := "bgb.1196.3.1.deletion-claim-requires-union-after-ownership-by-another"
abbrev ownerEnforcementBarSource := "bgb.1197.1.1.owner-creditor-may-not-enforce-for-own-satisfaction"
abbrev ownerInterestConditionSource := "bgb.1197.2.1.owner-interest-only-on-administration-request-by-another"
abbrev ownerInterestDurationSource := "bgb.1197.2.1.owner-interest-only-during-compulsory-administration"
abbrev mortgageToGroundChargeSource := "bgb.1198.1.mortgage-can-be-converted-to-ground-charge"
abbrev groundChargeToMortgageSource := "bgb.1198.1.ground-charge-can-be-converted-to-mortgage"
abbrev conversionRankSource := "bgb.1198.2.equal-or-lower-rank-consent-not-required-as-such"

private def premise (label : String) (value : Evidence) (refs : List String) : Guard := .fact label value refs
private def gap (label : String) (refs : List String) : Guard := premise label .unknown refs
private def complete (label : String) (value : Evidence) (refs : List String) : Guard :=
  premise label (if value == .no then .unknown else value) refs
private def excludedBy (label : String) (value : Evidence) (refs : List String) : Guard :=
  premise label (match value with | .yes => .no | .disputed => .disputed | _ => .unknown) refs
private def tick (o : Observation) : Option Tick := o.when?.bind Moment.tick?
private def before (a b : Moment) : Bool := a.noLaterThan b && !b.noLaterThan a
private def same (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a
private def fromTick (t : Option Tick) (refs : List String) (label : String) (test : Tick → Guard) : Guard :=
  match t with | some t => test t | none => gap label refs
private def timing (label : String) (refs : List String) (a b : Observation) (accept : Moment → Moment → Bool) : Guard :=
  match a, b with
  | .occurred x, .occurred y => .check label (accept x y)
  | .disputed, _ | _, .disputed => premise label .disputed refs
  | .absent, _ | _, .absent => .bottom
  | _, _ => gap label refs
private def tiedTick (o : Observation) (t : Option Tick) (label : String) (refs : List String) : Guard :=
  match o with
  | .occurred _ => fromTick (tick o) refs label (fun seen => fromTick t refs label (fun t => .check label (t == seen)))
  | .absent => .bottom
  | .disputed => premise label .disputed refs
  | .unknown => gap label refs
private def branch (id : String) (sources : List String) (subject outcome : String) (guard : Guard) (t : Option Tick := none) : Branch String :=
  ⟨id, sources.eraseDups, subject, outcome, guard, if guard.established then t else none⟩

inductive ChargeBasis where
  | ordinaryEntry (f : GroundChargeEntry)
  | separatelyProved (began : Observation) (effectivelyEstablishedForThisLand : Evidence)
  | unknown | disputed
  deriving Repr

structure EstablishedCharge where
  charge : GroundCharge
  origin : ChargeBasis
  legallyExistsForThisLandAtReview : Evidence := .unknown
  deriving Repr

def EstablishedCharge.began (f : EstablishedCharge) : Observation :=
  match f.origin with
  | .ordinaryEntry e => e.effectiveAt
  | .separatelyProved began _ => began
  | .unknown => .unknown
  | .disputed => .disputed

def EstablishedCharge.scope (f : EstablishedCharge) (refs : List String) : Guard :=
  let c := f.charge
  .all [c.scope, f.began.seen c.asOf "Die Grundschuld ist seit dem festgestellten Zeitpunkt begründet" refs,
    premise "Die konkret bezeichnete Grundschuld besteht im betrachteten Prüfungsumfang"
      f.legallyExistsForThisLandAtReview refs,
    match f.origin with
    | .ordinaryEntry e => .all [e.established,
        .check "Bestellung und spätere Akte betreffen dieselbe Grundschuld am selben Grundstück mit bestimmtem Kapital"
          (e.mortgageIndependentCharge.id == c.id && e.mortgageIndependentCharge.land.id == c.land.id &&
            e.mortgageIndependentCharge.capital == c.capital && e.mortgageIndependentCharge.asOf.noLaterThan c.asOf)]
    | .separatelyProved _ verified => premise "Wirksame Entstehung gerade dieser Grundschuld ist gesondert festgestellt" verified refs
    | .unknown => gap "Wirksame Grundschuldbestellung mit Rechtsgrund, Gegenstand und Vollzugszeitpunkt" refs
    | .disputed => premise "Wirksame Grundschuldbestellung ist streitig" .disputed refs]

private def EstablishedCharge.at (f : EstablishedCharge) (when : Observation) (refs : List String) : Guard :=
  .all [f.scope refs, when.seen f.charge.asOf "Maßgebliches Ereignis ist mit Zeitpunkt belegt" refs,
    timing "Die Grundschuld ist beim bezeichneten Ereignis bereits begründet" refs f.began when Moment.noLaterThan]

inductive MortgageQuestion where
  | propertySatisfactionUnder1147
  | mandatoryTransferWithDebtUnder1153
  | otherIdentifiedMortgageRule (reference : String) (definedScopeCompatibleWithIndependence : Evidence)
  | unknown | disputed
  deriving Repr

def mortgageAnalogyRules (f : EstablishedCharge) (q : MortgageQuestion) : List (Branch String) :=
  let c := f.charge
  let source := [mortgageAnalogySource]
  let (positive, negative, name, used) := match q with
    | .propertySatisfactionUnder1147 => (Guard.top, Guard.bottom, "§ 1147", [MortgageRealizationAndRedemption.enforcementSource])
    | .mandatoryTransferWithDebtUnder1153 => (Guard.bottom, Guard.top, "§ 1153", [MortgageTransferAndLetterReliance.transitionSource])
    | .otherIdentifiedMortgageRule name compatible =>
      let known := premise "Die bezeichnete Vorschrift passt im genau bestimmten Umfang zur von einer Forderung unabhängigen Grundschuld"
        compatible source
      let identified := Guard.check "Konkrete Norm und Rechtsfrage der entsprechend anzuwendenden Hypothekenregel sind bezeichnet" !name.isEmpty
      (.all [identified, known], .all [identified, .deny known], name, [])
    | .unknown => (gap "Konkrete Hypothekenvorschrift und rechtlich einschlägiger Umfang" source,
        gap "Konkrete Hypothekenvorschrift und rechtlich einschlägiger Umfang" source, "die betreffende Vorschrift", [])
    | .disputed =>
      let conflict := premise "Die entsprechende Anwendung der konkreten Hypothekenvorschrift ist streitig" .disputed source
      (conflict, conflict, "die betreffende Vorschrift", [])
  [branch "1192-mortgage-rule-applies-by-analogy-for-the-identified-question" (source ++ used) c.id
    s!"{name} findet in der konkret bezeichneten Rechtsfrage auf diese Grundschuld entsprechende Anwendung."
    (.all [f.scope source, positive]),
   branch "1192-accessoriness-excludes-this-mortgage-rule-for-ground-charge" (source ++ used) c.id
    s!"Die in {name} konkret geprüfte Abhängigkeit von einer Forderung ist auf die Grundschuld nicht übertragbar."
    (.all [f.scope source, negative])]

inductive GroundChargePurpose where
  | securesMonetaryClaim (claim : String) (legallyMonetaryAndSecured : Evidence)
  | securesNonMonetaryClaim (claim : String) (legallyNonMonetaryAndSecured : Evidence)
  | noneSecured (legallyEstablished : Evidence)
  | unknown | disputed
  deriving Repr

def GroundChargePurpose.securityScope (p : GroundChargePurpose) (claim : String) (refs : List String) : Guard :=
  match p with
  | .securesMonetaryClaim id q | .securesNonMonetaryClaim id q => .all [
      .check "Sicherungszweck betrifft den bezeichneten Anspruch" (!claim.isEmpty && id == claim),
      premise "Die Grundschuld wurde zur Sicherung gerade dieses Anspruchs verschafft" q refs]
  | .noneSecured q => excludedBy "Die Grundschuld sichert für diese Prüfung keinen Anspruch" q refs
  | .unknown => gap "Sicherungszweck der konkret bezeichneten Grundschuld" refs
  | .disputed => premise "Sicherungszweck der konkreten Grundschuld ist streitig" .disputed refs

def GroundChargePurpose.isMoneySecurity (p : GroundChargePurpose) (refs : List String) : Guard :=
  match p with
  | .securesMonetaryClaim id q =>
    if id.isEmpty then gap "Die gesicherte Geldforderung muss bezeichnet werden" refs
    else complete "Die Grundschuld dient zur maßgeblichen Zeit rechtlich der Sicherung gerade einer Geldforderung" q refs
  | .securesNonMonetaryClaim id q =>
    if id.isEmpty then gap "Der nicht auf Geld gerichtete Anspruch muss bezeichnet werden" refs
    else excludedBy "Rechtlich ist der zugeordnete Anspruch keine Geldforderung" q refs
  | .noneSecured q => excludedBy "Zu dieser Grundschuld ist nachweislich keine Forderung in Sicherung gegeben" q refs
  | .unknown => gap "Rechtlich ist noch zu bestimmen, ob die Grundschuld eine Geldforderung sichert" refs
  | .disputed => premise "Sicherung einer Geldforderung im relevanten Zeitpunkt ist streitig" .disputed refs

structure SecurityAgreement where
  id : String
  groundCharge : String
  parcel : String
  owner : String
  formerCreditor : String
  securedClaim : String
  occurred : Observation := .unknown
  formerCreditorJoinedAgreementForThisRight : Evidence := .unknown
  effectivelyGovernsThisGroundCharge : Evidence := .unknown
  deriving Repr

structure GroundChargeTransfer where
  id : String
  sameGroundCharge : String
  sameParcel : String
  formerCreditor : String
  acquirer : String
  occurred : Observation := .unknown
  formerCreditorAtTransfer : Evidence := .unknown
  laterCreditorAcquiredEffectively : Evidence := .unknown
  deriving Repr

def GroundChargeTransfer.scope (r : GroundChargeTransfer) (v : EstablishedCharge) (refs : List String) : Guard :=
  let c := v.charge
  .all [v.at r.occurred refs,
    .check "Erwerb betrifft dieselbe Grundschuld und zwei verschiedene Gläubigerpersonen"
      (!r.id.isEmpty && r.sameGroundCharge == c.id && r.sameParcel == c.land.id && !r.formerCreditor.isEmpty &&
        !r.acquirer.isEmpty && r.formerCreditor != r.acquirer),
    premise "Bisherige Gläubigerperson war vor Erwerb Inhaberin des konkret zugeordneten Rechts" r.formerCreditorAtTransfer refs,
    premise "Dieser Erwerber hat dieselbe konkrete Grundschuld wirksam erworben" r.laterCreditorAcquiredEffectively refs]

inductive DefenseBasis where
  | alreadyArisingFromSecurityAgreement (r : SecurityAgreement) (arose : Observation)
  | subsequentlyArisingFromSecurityAgreement (r : SecurityAgreement) (arose : Observation)
  | outsideSecurityAgreement (reason : String) (lawfullyClassified : Evidence)
  | unknown | disputed
  deriving Repr

structure DefenseCase where
  right : EstablishedCharge
  transfer : GroundChargeTransfer
  purpose : GroundChargePurpose
  id : String
  byOwner : String
  againstCreditor : String
  raised : Observation := .unknown
  basis : DefenseBasis := .unknown
  ownerWhenRaised : Evidence := .unknown
  acquirerHoldsRightWhenRaised : Evidence := .unknown
  currentOwnerLegallySucceedsOriginalAgreementParty : Evidence := .unknown
  earlierCreditorInSameAcquisitionChain : Evidence := .unknown
  defenseAvailableAgainstThisRightWhenRaised : Evidence := .unknown
  deriving Repr

private def DefenseCase.raisedScope (f : DefenseCase) (refs : List String) : Guard :=
  .all [f.right.at f.raised refs, f.transfer.scope f.right refs,
    .check "Bezeichnete Einrede richtet sich an den konkreten Erwerber der Grundschuld"
      (!f.id.isEmpty && !f.byOwner.isEmpty && f.againstCreditor == f.transfer.acquirer),
    timing "Erwerb der Grundschuld liegt spätestens bei der Prüfung der Einrede vor" refs
      f.transfer.occurred f.raised Moment.noLaterThan,
    premise "Die Einrede wird von dem Eigentümer des belasteten Grundstücks zum maßgeblichen Zeitpunkt erhoben" f.ownerWhenRaised refs,
    premise "Der Erwerber ist beim geprüften Vorgang Inhaber dieser Grundschuld" f.acquirerHoldsRightWhenRaised refs]

private def DefenseCase.agreementScope (f : DefenseCase) (r : SecurityAgreement) (arose : Observation)
    (aroseAfterTransfer : Bool) (refs : List String) : Guard :=
  let c := f.right.charge
  .all [f.purpose.securityScope r.securedClaim refs,
    .check "Sicherungsvereinbarung trägt die Einrede des Eigentümers gegen dieselbe Grundschuld und mit dem bisherigen Gläubiger"
      (!r.id.isEmpty && r.groundCharge == c.id && r.parcel == c.land.id && !r.formerCreditor.isEmpty && !r.owner.isEmpty),
    if r.owner == f.byOwner then Guard.top
      else premise "Der heutige Eigentümer kann die Einrede aus dem Vertrag eines früheren Eigentümers rechtlich herleiten"
        f.currentOwnerLegallySucceedsOriginalAgreementParty refs,
    if r.formerCreditor == f.transfer.formerCreditor then Guard.top
      else premise "Der Vertragspartner des Sicherungsvertrags ist in der belegten Rechtskette ein früherer Gläubiger genau dieser Grundschuld"
        f.earlierCreditorInSameAcquisitionChain refs,
    r.occurred.seen c.asOf "Rechtlich zugrunde liegender Sicherungsvertrag ist belegt" refs,
    timing "Sicherungsvereinbarung mit dem bisherigen Gläubiger besteht vor dem Erwerb" refs r.occurred f.transfer.occurred before,
    timing "Entstehung der Einrede ist bei oder nach der Festlegung des Sicherungsvertrags festgestellt" refs
      r.occurred arose Moment.noLaterThan,
    timing "Die Einrede ist bei ihrer Geltendmachung bereits entstanden" refs arose f.raised Moment.noLaterThan,
    if aroseAfterTransfer then timing "Voraussetzung der Einrede aus dem bisherigen Sicherungsvertrag tritt erst nach Erwerb ein"
        refs f.transfer.occurred arose before
      else timing "Diese Einrede entsteht spätestens bei Erwerb der Grundschuld" refs arose f.transfer.occurred Moment.noLaterThan,
    premise "Der bezeichnete bisherige Gläubiger ist Vertragspartner des Sicherungsvertrags für genau dieses Recht"
      r.formerCreditorJoinedAgreementForThisRight refs,
    premise "Die Einrede leitet sich rechtlich aus dem konkret zugeordneten Sicherungsvertrag her"
      r.effectivelyGovernsThisGroundCharge refs]

private def DefenseCase.securityAgreementBasis (f : DefenseCase) (refs : List String) : Guard :=
  match f.basis with
  | .alreadyArisingFromSecurityAgreement r arose => f.agreementScope r arose false refs
  | .subsequentlyArisingFromSecurityAgreement r arose => f.agreementScope r arose true refs
  | .outsideSecurityAgreement _ verified => excludedBy "Die Einrede stützt sich nachweislich auf keinen Sicherungsvertrag für diese Grundschuld" verified refs
  | .unknown => gap "Sicherungsvertrag, konkreter Einredegrund und zeitlicher Geltungsbereich der Einrede" refs
  | .disputed => premise "Herkunft der Einrede aus dem Sicherungsvertrag ist streitig" .disputed refs

def defenseRules (f : DefenseCase) : List (Branch String) :=
  let c := f.right.charge
  let refs := [securityDefensesSource, limitedRegisterDefenseSource]
  let context := f.raisedScope refs
  let applicable := Guard.all [context, f.securityAgreementBasis refs,
    premise "Die konkret hergeleitete Einrede steht dem Eigentümer beim maßgeblichen Vorgang gegen diese Grundschuld zu"
      f.defenseAvailableAgainstThisRightWhenRaised refs]
  let elsewhere := match f.basis with
    | .outsideSecurityAgreement name verified => .all [.check "Gesonderte Rechtsbeziehung ist bezeichnet" !name.isEmpty,
        premise "Einrede hat eine andere Rechtsgrundlage als den Sicherungsvertrag" verified [residualMortgageDefensesSource]]
    | .alreadyArisingFromSecurityAgreement .. | .subsequentlyArisingFromSecurityAgreement .. => Guard.bottom
    | .unknown => gap "Sicherungsvertrag und gesonderte Rechtsbeziehung sind für die Einrede abzugrenzen" [residualMortgageDefensesSource]
    | .disputed => premise "Einredegrundlage ist streitig" .disputed [residualMortgageDefensesSource]
  [branch "1192-security-agreement-defense-can-be-raised-against-this-transferee" [securityDefensesSource] (c.id ++ ", " ++ f.id)
    "Der Eigentümer kann die genau bestimmte Einrede aus dem Sicherungsvertrag auch diesem Erwerber entgegenhalten."
    applicable (tick f.raised),
   branch "1192-1157-sentence-2-does-not-defeat-this-security-defense" [limitedRegisterDefenseSource] (c.id ++ ", " ++ f.id)
    "§ 1157 Satz 2 findet im Umfang dieser Einrede der Sicherungsgrundschuld keine Anwendung."
    applicable (tick f.raised),
   branch "1192-1157-remains-unaffected-for-other-defenses" [residualMortgageDefensesSource] (c.id ++ ", " ++ f.id)
    "Für die gesondert eingeordnete andere Einrede bleibt § 1157 im Rahmen seiner eigenen Voraussetzungen unberührt."
    (.all [context, elsewhere]) (tick f.raised)]

inductive InterestRuleQuestion where
  | registerInterestRate
  | otherRateRule (actualReference : String) (legallyWithinInterestAnalogy : Evidence)
  | unknown | disputed
  deriving Repr

structure GroundChargeInterestReview where
  established : EstablishedCharge
  interestRate : Rate
  interestSpecifiedUnderThisCharge : Evidence := .unknown
  question : InterestRuleQuestion
  deriving Repr

def interestAnalogyRule (f : GroundChargeInterestReview) : Branch String :=
  let c := f.established.charge
  let refs := [interestAnalogySource]
  let (testedRule, guard) := match f.question with
    | .registerInterestRate => ("§ 1115 Absatz 1", Guard.top)
    | .otherRateRule name legal => (name, .all [.check "Anschlussvorschrift zu Zinsen und genauer Umfang sind bezeichnet" !name.isEmpty,
        premise "Genau die bezeichnete Hypothekenvorschrift ist im geprüften Umfang eine Vorschrift über Zinsen"
          legal refs])
    | .unknown => ("die betreffende Vorschrift", gap "Konkret einschlägige Vorschrift über Hypothekenzinsen" refs)
    | .disputed => ("die betreffende Vorschrift", premise "Rechtlich einschlägige Hypothekenzinsregel ist streitig" .disputed refs)
  branch "1192-identified-mortgage-interest-rule-applies-to-ground-charge-interest" refs c.id
    s!"{testedRule} gilt im bezeichneten Umfang für die Zinsen der konkret festgestellten Grundschuld."
    (.all [f.established.scope refs, .check "Grundschuldzinssatz ist als Prozentzahl bestimmt" f.interestRate.valid,
      premise "Diese Zinsen gehören rechtlich zum Inhalt derselben Grundschuld" f.interestSpecifiedUnderThisCharge refs, guard])

inductive NoticeRole where
  | owner | creditor | unknown | disputed
  deriving Repr

structure GroundChargeNotice where
  id : String
  groundCharge : String
  parcel : String
  declarant : String
  toParty : String
  role : NoticeRole
  received : Observation := .unknown
  byHeldStatedRoleAtReceipt : Evidence := .unknown
  recipientLegallyQualifiesAtReceipt : Evidence := .unknown
  validTerminationOfPreciselyThisCapital : Evidence := .unknown
  deriving Repr

def GroundChargeNotice.scope (n : GroundChargeNotice) (f : EstablishedCharge) (refs : List String) : Guard :=
  let c := f.charge
  .all [f.at n.received refs,
    .check "Kündigende Person, Empfänger und genau betroffene Grundschuld am Grundstück sind bezeichnet"
      (!n.id.isEmpty && n.groundCharge == c.id && n.parcel == c.land.id && !n.declarant.isEmpty && !n.toParty.isEmpty && n.declarant != n.toParty),
    match n.role with
    | .owner | .creditor => premise "Die kündigende Person ist beim Zugang Eigentümer oder Gläubiger der Grundschuld"
        n.byHeldStatedRoleAtReceipt refs
    | .unknown => gap "Kündigender Teil ist rechtlich als Eigentümer oder Gläubiger einzuordnen" refs
    | .disputed => premise "Berechtigung des kündigenden Teils ist streitig" .disputed refs,
    premise "Die Kündigung ist gegenüber dem beim Zugang dafür rechtlich maßgeblichen Empfänger erklärt"
      n.recipientLegallyQualifiesAtReceipt refs,
    premise "Konkret zugegangene Erklärung erfasst wirksam gerade dieses Grundschuldkapital" n.validTerminationOfPreciselyThisCapital refs]

inductive AlternateCapitalTrigger where
  | otherNoticePeriod (months : Nat)
  | legallyDifferentTrigger (description : String) (trigger : Observation) (legalEffectEstablished : Evidence)
  | unknown | disputed
  deriving Repr

structure CapitalDeparture where
  agreement : String
  groundCharge : String
  parcel : String
  trigger : AlternateCapitalTrigger
  actuallyPrescribesDepartureForThisCapital : Evidence := .unknown
  validApartFrom1193AtReview : Evidence := .unknown
  deriving Repr

inductive CapitalTerms where
  | statutory (applicableDepartureExcluded : Evidence)
  | differs (record : CapitalDeparture)
  | unknown | disputed
  deriving Repr

structure CapitalMaturityCase where
  right : EstablishedCharge
  purpose : GroundChargePurpose
  terms : CapitalTerms
  notice : Record GroundChargeNotice := {}
  statutoryWaitingCalculationLegallyApplicable : Evidence := .unknown
  deriving Repr

private def CapitalDeparture.bindsRecord (r : CapitalDeparture) (f : EstablishedCharge) (refs : List String) : Guard :=
  .all [.check "Abweichende Regel betrifft genau das Kapital dieser Grundschuld am bezeichneten Grundstück"
      (!r.agreement.isEmpty && r.groundCharge == f.charge.id && r.parcel == f.charge.land.id),
    premise "Die konkret bezeichnete Regel weicht von § 1193 Absatz 1 ab"
      r.actuallyPrescribesDepartureForThisCapital refs]

private def CapitalMaturityCase.statutoryUse (f : CapitalMaturityCase) (refs : List String) : Guard :=
  let noEffectiveDeparture := match f.terms with
    | .statutory noDeparture => complete "Weitere wirksame abweichende Bestimmungen sind für dieses Kapital ausgeschlossen" noDeparture refs
    | .differs r => .all [r.bindsRecord f.right refs, .deny (premise "Abweichung ist im Übrigen wirksamer Inhalt gerade dieser Grundschuld"
        r.validApartFrom1193AtReview refs)]
    | .unknown => gap "Anwendbare abweichende Regel zur Kapitalfälligkeit" refs
    | .disputed => premise "Vereinbarung und gesetzliche Behandlung der Kapitalfälligkeit sind streitig" .disputed refs
  .any [f.purpose.isMoneySecurity refs, noEffectiveDeparture]

private def firstAfter (start : Moment) (months : Nat) : Option Moment := do
  let day ← (Deadlines.evaluate .statute (.period start.day .event (.months months) .other)).firstAfter?
  return ⟨day, 0⟩

private def CapitalMaturityCase.afterWaiting (f : CapitalMaturityCase) (months : Nat) (refs : List String) : Guard :=
  f.notice.guard "Wirksam zugegangene Kündigung des konkreten Grundschuldkapitals" refs (fun n =>
    .all [n.scope f.right refs,
      premise "Gesetzlicher kalendarischer Fristenbeginn und die unverschobene Ereignisfrist sind für die Wartezeit rechtlich bestimmt"
        f.statutoryWaitingCalculationLegallyApplicable refs,
      match n.received.when?.bind (fun t => firstAfter t months) with
      | some boundary => .check s!"Geprüfte Kündigungsfrist ist seit Zugang abgelaufen ({boundary.display})"
          (boundary.noLaterThan f.right.charge.asOf)
      | none => gap "Erste Zeitmarke nach der geprüften Kündigungsfrist" refs])

private def CapitalMaturityCase.clockTick (f : CapitalMaturityCase) (months : Nat) : Option Tick := do
  let n ← f.notice.selected
  let t ← n.received.when?
  let deadline ← firstAfter t months
  deadline.tick?

def capitalMaturityRules (f : CapitalMaturityCase) : List (Branch String) :=
  let c := f.right.charge
  let refs := [capitalMaturitySource, eitherMayTerminateSource, sixMonthsSource]
  let standing := f.right.scope refs
  let normal := Guard.all [standing, f.statutoryUse refs]
  let proposed := match f.terms with
    | .differs r => r.bindsRecord f.right [permittedDepartureSource, mandatorySecurityMaturitySource]
    | .statutory known => excludedBy "Die konkret ausgewertete Akte enthält keine abweichenden Kapitalfälligkeitsbestimmungen" known [permittedDepartureSource]
    | .unknown => gap "Abweichende Vereinbarung zur Fälligkeit dieses Kapitals" [permittedDepartureSource]
    | .disputed => premise "Abweichende Bestimmung ist streitig" .disputed [permittedDepartureSource]
  let moneySecurity := f.purpose.isMoneySecurity [mandatorySecurityMaturitySource]
  let departureAllowed := Guard.all [standing, proposed, .deny moneySecurity]
  let alternateEffects := match f.terms with
    | .differs r =>
      let legal := Guard.all [departureAllowed,
        premise "Abweichung ist im Übrigen wirksamer Inhalt gerade dieser Grundschuld"
          r.validApartFrom1193AtReview [permittedDepartureSource]]
      match r.trigger with
      | .otherNoticePeriod months =>
        let parsed := if months == 0 then gap "Kein Monatslauf ist gesondert als anderer Auslöser zu bestimmen" [permittedDepartureSource]
          else f.afterWaiting months [permittedDepartureSource, eitherMayTerminateSource]
        [branch "1193-capital-due-after-permitted-different-notice-period" [permittedDepartureSource] c.id
          s!"Das Grundschuldkapital ist nach wirksamer Kündigung und Ablauf der hier wirksam bestimmten {months} Monate fällig."
          (.all [legal, parsed]) (f.clockTick months)]
      | .legallyDifferentTrigger name when effect =>
        [branch "1193-capital-due-on-other-legally-permitted-trigger" [permittedDepartureSource] c.id
          s!"Das Grundschuldkapital ist aufgrund der im Fall wirksam abweichend bestimmten Fälligkeitsvoraussetzung fällig ({name})."
          (.all [legal, .check "Andere Fälligkeitsvoraussetzung ist bezeichnet" !name.isEmpty,
            f.right.at when [permittedDepartureSource],
            premise "Dieser konkret zugeordnete Eintritt bewirkt nach dem vereinbarten Inhalt die Kapitalfälligkeit"
              effect [permittedDepartureSource]]) (tick when)]
      | .unknown | .disputed =>
        [branch "1193-effect-of-other-permitted-maturity-rule" [permittedDepartureSource] c.id
          "Die konkrete Fälligkeitswirkung der abweichenden Regel ist in der Akte zu bestimmen."
          (.all [legal, premise "Rechtlich einschlägiger alternativer Fälligkeitsauslöser"
            (match r.trigger with | .disputed => .disputed | _ => .unknown) [permittedDepartureSource]])]
    | _ => []
  [branch "1193-statutory-capital-maturity-requires-notice" [capitalMaturitySource] c.id
    "Unter der gesetzlichen Grundschuldregel ist eine vorausgehende Kündigung für die Fälligkeit des Kapitals erforderlich."
    normal,
   branch "1193-notice-may-be-given-by-owner-or-creditor" [eitherMayTerminateSource] c.id
    "Eigentümer oder Gläubiger kann nach dem gesetzlichen Regime kündigen. Die Erklärung der historisch berechtigten Person ist dem zutreffenden Empfänger wirksam zugegangen."
    (.all [normal, f.notice.guard "Konkrete Kündigung durch Eigentümer oder Gläubiger" refs (fun n => n.scope f.right refs)])
    (f.notice.selected.bind (fun n => tick n.received)),
   branch "1193-statutory-capital-due-after-notice-and-six-months" refs c.id
    "Das Grundschuldkapital ist durch die konkret zugegangene Kündigung und den Ablauf der gesetzlichen Frist von sechs Monaten fällig."
    (.all [normal, f.afterWaiting 6 refs]) (f.clockTick 6),
   branch "1193-specified-different-terms-may-depart-from-statutory-maturity" [permittedDepartureSource] c.id
    "Für diese Grundschuld ist die konkret bezeichnete Abweichung von der gesetzlichen Fälligkeitsregel zulässig."
    departureAllowed,
   branch "1193-money-claim-security-forbids-this-departure" [mandatorySecurityMaturitySource] c.id
    "Die konkret geprüfte Abweichung ist unzulässig, weil die Grundschuld zur Sicherung einer Geldforderung dient."
    (.all [standing, proposed, moneySecurity])] ++ alternateEffects

inductive ChargePaymentComponent where
  | principal | interest | ancillary | unknown | disputed
  deriving Repr

structure SelectedPaymentPlace where
  record : String
  place : String
  groundCharge : String
  parcel : String
  legallyDeterminesPlaceForThisComponent : Evidence := .unknown
  deriving Repr

inductive PaymentPlaceTerm where
  | statutory (applicableDepartureExcluded : Evidence)
  | altered (differentPlace : SelectedPaymentPlace)
  | unknown | disputed
  deriving Repr

structure PaymentPlaceCase where
  right : EstablishedCharge
  component : ChargePaymentComponent
  componentOwedUnderThisCharge : Evidence := .unknown
  registry : String
  seat : String
  actualOfficeAndSeatForThisLand : Evidence := .unknown
  terms : PaymentPlaceTerm
  deriving Repr

def paymentPlaceRules (f : PaymentPlaceCase) : List (Branch String) :=
  let c := f.right.charge
  let refs := [registrySeatSource, agreedPaymentPlaceSource]
  let (owed, component) := match f.component with
    | .principal => (Guard.top, "Kapital")
    | .interest => (Guard.top, "Zinsen")
    | .ancillary => (Guard.top, "Nebenleistung")
    | .unknown => (gap "Kapital, Zinsen oder andere Nebenleistung sind konkret einzuordnen" refs, "Leistung")
    | .disputed => (premise "Art der zu zahlenden Leistung ist streitig" .disputed refs, "Leistung")
  let common := Guard.all [f.right.scope refs, owed,
    premise "Die bezeichnete Leistung ist für diese Grundschuld geschuldet" f.componentOwedUnderThisCharge refs]
  let (regular, express, alternativePlace) := match f.terms with
    | .statutory e => (complete "Anderer Zahlungsort ist für die konkrete Leistung nach vollständiger Prüfung nicht bestimmt" e refs,
        excludedBy "Keine abweichende Bestimmung wurde für diese Leistung getroffen" e refs, "zu bestimmen")
    | .altered a =>
      let guard := Guard.all [.check "Ortsbestimmung erfasst denselben Leistungsgegenstand und dasselbe Grundstück"
          (!a.record.isEmpty && !a.place.isEmpty && a.groundCharge == c.id && a.parcel == c.land.id),
        premise "Anderer Zahlungsort ist für genau diese Leistung wirksam bestimmt"
          a.legallyDeterminesPlaceForThisComponent refs]
      let noProof := if guard.established then Guard.bottom
        else gap "Möglicherweise anderweitige wirksame Bestimmung des Zahlungsorts" refs
      (noProof, guard, a.place)
    | .unknown => (gap "Zahlungsortbestimmung ist noch zu prüfen" refs, gap "Zahlungsortbestimmung ist noch zu prüfen" refs, "zu bestimmen")
    | .disputed =>
      let disputed := premise "Besondere Bestimmung über den Zahlungsort ist streitig" .disputed refs
      (disputed, disputed, "streitig")
  [branch "1194-exact-component-payable-at-seat-of-competent-registry" [registrySeatSource] c.id
    s!"Gesetzlicher Zahlungsort für {component} ist der Sitz des einschlägigen Grundbuchamts in {f.seat}."
    (.all [common, regular, .check "Grundbuchamt und sein Sitz sind bezeichnet" (!f.registry.isEmpty && !f.seat.isEmpty),
      premise "Festgestellter Amtsitz gehört zum für diese Grundschuld maßgeblichen Grundbuchamt" f.actualOfficeAndSeatForThisLand refs]),
   branch "1194-the-exact-component-is-payable-at-the-other-fixed-place" [agreedPaymentPlaceSource] c.id
    s!"Für {component} ist im konkret bezeichneten Fall abweichend der Zahlungsort {alternativePlace} bestimmt."
    (.all [common, express])]

inductive GroundChargeLetterForm where
  | bearer | named | book | unknown | disputed
  deriving Repr

structure GroundChargeLetter where
  right : EstablishedCharge
  letter : String
  form : GroundChargeLetterForm
  issued : Observation := .unknown
  genuineEffectiveLetterForThisCharge : Evidence := .unknown
  deriving Repr

def GroundChargeLetter.bearerScope (f : GroundChargeLetter) : Guard :=
  let refs := [bearerChargeSource, applyBearerRulesSource]
  .all [f.right.at f.issued refs, .check "Der ausgestellte Grundschuldbrief ist konkret bezeichnet" !f.letter.isEmpty,
    match f.form with
    | .bearer => Guard.top
    | .named | .book => Guard.bottom
    | .unknown => gap "Die konkrete Urkunde ist rechtlich als auf den Inhaber ausgestellter Grundschuldbrief einzuordnen" refs
    | .disputed => premise "Form dieses Grundschuldbriefs ist streitig" .disputed refs,
    premise "Es ist tatsächlich ein wirksamer Grundschuldbrief für genau diese dingliche Position ausgegeben"
      f.genuineEffectiveLetterForThisCharge refs]

structure BearerLetterPosition where
  letter : String
  groundCharge : String
  holder : String
  presented : Observation := .unknown
  presentlyHoldsLetter : Evidence := .unknown
  legallyEntitledToDisposeOfLetter : Evidence := .unknown
  correspondingHolderEntitlementEstablished : Evidence := .unknown
  deriving Repr

def bearerLetterRules (f : GroundChargeLetter) (p : BearerLetterPosition) : List (Branch String) :=
  let c := f.right.charge
  let refs := [applyBearerRulesSource]
  [branch "1195-bearer-letter-form-is-permitted" [bearerChargeSource] c.id
    "Die Grundschuld kann für diese Art der Bestellung mit einem auf den Inhaber ausgestellten Brief verbunden werden."
    c.scope,
   branch "1195-ground-charge-issued-with-a-bearer-letter" [bearerChargeSource] c.id
    "Diese Grundschuld ist mit auf den Inhaber ausgestelltem Grundschuldbrief bestellt."
    f.bearerScope (tick f.issued),
   branch "1195-bearer-bond-rules-correspondingly-apply-to-this-letter" refs f.letter
    "Auf den konkret bezeichneten Inhabergrundschuldbrief finden die Vorschriften über Inhaberschuldverschreibungen entsprechende Anwendung."
    f.bearerScope,
   branch "1195-this-bearer-letter-supports-specified-holder-position-under-793" refs f.letter
    "Die konkret belegte Inhaberposition für diesen Grundschuldbrief ist nach der eingegrenzten entsprechenden Anwendung von § 793 Absatz 1 legitimiert."
    (.all [f.bearerScope,
      .check "Inhaberbeleg bezieht sich auf genau die Grundschuld und den ausgegebenen Brief"
        (p.letter == f.letter && p.groundCharge == c.id && !p.holder.isEmpty),
      p.presented.seen c.asOf "Die Inhaberposition ist beim bezeichneten Vorgang rechtlich belegt" refs,
      timing "Der auf den Inhaber ausgestellte Brief besteht bei seinem Gebrauch bereits" refs f.issued p.presented Moment.noLaterThan,
      premise "Diese Person ist beim geprüften Vorgang Inhaber des konkret bezeichneten Briefes" p.presentlyHoldsLetter refs,
      premise "Sie ist zur Verfügung über diese Urkunde berechtigt" p.legallyEntitledToDisposeOfLetter refs,
      premise "Der beantragte konkrete Geltendmachungsumfang ist in entsprechender Anwendung rechtlich geprüft"
        p.correspondingHolderEntitlementEstablished refs]) (tick p.presented)]

inductive OwnerCreationRestriction where
  | excluded (comprehensivelyReviewed : Evidence)
  | intervening (application : Record RegisterApplication) (restriction : Record RestrictionEvent)
      (declarationCancelledBeforeRestriction : Evidence)
  | unknown | disputed
  deriving Repr

structure OwnerDeclaration where
  groundCharge : String
  parcel : String
  declaringOwner : String
  registrationFor : String
  recipientRegistry : String
  received : Observation := .unknown
  ownerEntitledWhenDeclaring : Evidence := .unknown
  paymentFromLandDeclaredForThisOwner : Evidence := .unknown
  remainsBindingBeforeRestriction : Evidence := .unknown
  deriving Repr

structure OwnerChargeCreation where
  id : String
  charge : GroundCharge
  registry : String
  competentRegistry : Evidence := .unknown
  declaration : OwnerDeclaration
  registration : Record LandRegisterTransactions.RegisterRecord := {}
  completed : Observation := .unknown
  qualifiedOtherConditions : Evidence := .unknown
  declarationContinuesAtCompletion : Evidence := .unknown
  restriction : OwnerCreationRestriction := .unknown
  deriving Repr

private def OwnerChargeCreation.matter (o : OwnerChargeCreation) : LandRegisterTransactions.Matter :=
  ⟨o.id, o.charge.land.id, o.declaration.declaringOwner, o.declaration.registrationFor,
    o.registry, o.competentRegistry, o.charge.asOf.tick?.getD 0⟩

private def OwnerChargeCreation.selfScope (f : OwnerChargeCreation) (refs : List String) : Guard :=
  let c := f.charge
  let d := f.declaration
  .all [c.scope, .check "Bestellung derselben Grundschuld soll an genau den historisch erklärenden Eigentümer erfolgen"
      (!f.id.isEmpty && d.groundCharge == c.id && d.parcel == c.land.id &&
        !d.declaringOwner.isEmpty && d.declaringOwner == d.registrationFor),
    premise "Diese Person ist beim materiell maßgeblichen Vorgang verfügungsberechtigter Eigentümer"
      d.ownerEntitledWhenDeclaring refs]

private def OwnerChargeCreation.formScope (f : OwnerChargeCreation) (refs : List String) : Guard :=
  let d := f.declaration
  .all [f.selfScope refs, f.matter.identified,
    .check "Eigentümererklärung gegenüber dem zuständigen Grundbuchamt ist eindeutig zugeordnet"
      (d.recipientRegistry == f.registry),
    d.received.seen f.charge.asOf "Eigentümer erklärt gegenüber dem Amt die Eintragung für sich" refs,
    premise "Rechtlich wirksame einseitige Erklärung bezeichnet diese Grundschuld zugunsten genau dieses Eigentümers"
      d.paymentFromLandDeclaredForThisOwner refs]

private def OwnerChargeCreation.protectedBy878 (f : OwnerChargeCreation) (refs : List String) : Guard :=
  let d := f.declaration
  match f.restriction with
  | .excluded _ => Guard.bottom
  | .intervening app restraint cancelled =>
    restraint.guard "Nachträgliche Verfügungsbeschränkung für dieselbe Bestellung" refs (fun r => .all [
      r.observation.observed f.matter.asOf "Konkrete Verfügungsbeschränkung ist eingetreten" refs,
      .check "Beschränkung trifft gerade die erklärende Eigentümerperson und denselben Bestellvorgang"
        (r.matter == f.id && r.restrictedPerson == d.declaringOwner),
      premise "Verfügungsbeschränkung betrifft die konkret geprüfte Bestellung rechtlich"
        r.affectsThisDisposition refs,
      fromTick (tick d.received) refs "Zeitliche Zuordnung der bindenden Erklärung" (fun t =>
        .check "Bindende Erklärung geht der Verfügungsbeschränkung strikt voraus" (t < r.observation.atTime)),
      fromTick (tick f.completed) refs "Zeitliche Zuordnung des Bestellvollzugs" (fun t =>
        .check "Geprüfte Beschränkung ist bei Vollzug bereits relevant" (r.observation.atTime ≤ t)),
      premise "Erklärung ist im maßgeblichen Zeitpunkt vor der Beschränkung bereits rechtlich bindend"
        d.remainsBindingBeforeRestriction refs,
      .deny (premise "Die Erklärung war vor der Beschränkung bereits rechtlich erloschen" cancelled refs),
      app.guard "Derselben Bestellung zugeordneter Eintragungsantrag" refs (fun a => .all [
        a.observation.observed f.matter.asOf "Antrag beim Grundbuchamt ist mit Zeitpunkt belegt" refs,
        .check "Zugeordneter Eintragungsantrag ist vor der Beschränkung gestellt"
          (a.matter == f.id && a.registry == f.registry && a.action == .entry && a.observation.atTime < r.observation.atTime),
        premise "Der konkrete Antrag ist verfahrensrechtlich einschlägig" a.effectiveApplication refs])])
  | .unknown => gap "Eine mögliche einschlägige Verfügungsbeschränkung ist noch zu prüfen" refs
  | .disputed => premise "Verfügungsbeschränkung in dieser Bestellung ist streitig" .disputed refs

def ownerCreationRules (f : OwnerChargeCreation) : List (Branch String) :=
  let c := f.charge
  let refs := [initiallyOwnerCreationSource, initiallyOwnerProtectionSource]
  let protection := f.protectedBy878 refs
  let clear := match f.restriction with
    | .excluded e => complete "Weitere für die Bestellung rechtlich relevante Beschränkungen sind ausgeschlossen" e refs
    | _ => protection
  let completeAt := do
    let declared ← tick f.declaration.received
    let entry ← f.registration.selected
    pure (max declared entry.observation.atTime)
  [branch "1196-owner-may-be-initial-ground-charge-holder" [initiallyOwnerSource] c.id
    "Der Eigentümer darf die konkret bezeichnete Grundschuld für sich bestellen."
    (f.selfScope [initiallyOwnerSource]),
   branch "1196-owner-ground-charge-constituted-by-declaration-and-entry" [initiallyOwnerCreationSource] c.id
    "Durch wirksame Erklärung gegenüber dem Grundbuchamt und Eintragung ist die Grundschuld für den damaligen Eigentümer bestellt."
    (.all [f.formScope refs, clear,
      LandRegisterTransactions.matchingRegisterRecord f.registration f.matter .entry f.matter.asOf initiallyOwnerCreationSource,
      tiedTick f.completed completeAt "Der Zeitpunkt des Vollzugs beider Bestellungsvoraussetzungen ist ermittelt" refs,
      premise "Die weiteren rechtlichen Voraussetzungen dieser Eigentümerbestellung sind beim Vollzug erfüllt" f.qualifiedOtherConditions refs,
      premise "Die Erklärung ist bei Vollzug beider Voraussetzungen noch wirksam" f.declarationContinuesAtCompletion refs]) (tick f.completed),
   branch "1196-878-protects-the-specific-owner-ground-charge-creation" [initiallyOwnerProtectionSource] c.id
    "Bei dieser Eigentümerbestellung schützt § 878 die bindende Erklärung und den zugeordneten Antrag vor der konkreten späteren Verfügungsbeschränkung."
    (.all [f.formScope refs, protection])]

structure EarlierSeparateHolding where
  groundCharge : String
  parcel : String
  landOwner : String
  creditor : String
  atTime : Observation := .unknown
  legallyHeldByNonOwnerThen : Evidence := .unknown
  deriving Repr

inductive HoldingHistory where
  | earlierExternalCreditor (different : EarlierSeparateHolding)
  | continuouslyHeldOnlyByOwners (reviewComplete : Evidence)
  | unknown | disputed
  deriving Repr

inductive DeletionProvenance where
  | rankClaimOfAnotherMortgage | claimRegardingThisEncumbrance
  deriving BEq, Repr

structure OwnerUnionDeletionCase where
  right : EstablishedCharge
  union : String
  byOwner : String
  becameUnited : Observation := .unknown
  claimant : String
  provenance : DeletionProvenance
  groundChargeAndTitleDidUniteAtTime : Evidence := .unknown
  history : HoldingHistory
  otherStatutoryRequirementsAndStandingLegallyEstablished : Evidence := .unknown
  deriving Repr

private def OwnerUnionDeletionCase.historicallySeparate (f : OwnerUnionDeletionCase) (refs : List String) : Guard :=
  let c := f.right.charge
  match f.history with
  | .earlierExternalCreditor h => .all [f.right.at h.atTime refs,
      .check "Frühere Gläubigerstellung betrifft dieselbe Grundschuld am bezeichneten Grundstück"
        (h.groundCharge == c.id && h.parcel == c.land.id && !h.creditor.isEmpty && !h.landOwner.isEmpty && h.creditor != h.landOwner),
      timing "Die frühere Grundschuldzuordnung an einen Nichteigentümer liegt vor der konkreten Vereinigung"
        refs h.atTime f.becameUnited before,
      premise "Grundschuld stand dieser vom Eigentümer verschiedenen Person zur bezeichneten Zeit tatsächlich zu"
        h.legallyHeldByNonOwnerThen refs]
  | .continuouslyHeldOnlyByOwners e => excludedBy "Die Grundschuld stand vor der konkret geprüften Vereinigung nach vollständiger Prüfung keinem Nichteigentümer zu" e refs
  | .unknown => gap "Früherer Grundschuldinhaber, historischer Eigentümer und Zeitpunkt der zunächst getrennten Rechtszuordnung" refs
  | .disputed => premise "Die behauptete frühere Gläubigerstellung eines Nichteigentümers ist streitig" .disputed refs

def ownerUnionDeletionRules (f : OwnerUnionDeletionCase) : List (Branch String) :=
  let c := f.right.charge
  let refs := [ownerDeletionOnlyAfterOutsideHoldingSource]
  let origin := match f.provenance with
    | .rankClaimOfAnotherMortgage => MortgageArrearsAndDeletion.competingDeletionSource
    | .claimRegardingThisEncumbrance => MortgageArrearsAndDeletion.ownMortgageSource
  let prior := Guard.all [f.right.at f.becameUnited refs,
    .check "Vereinigung, Eigentümer und anspruchstellende Person sind bezeichnet"
      (!f.union.isEmpty && !f.byOwner.isEmpty && !f.claimant.isEmpty),
    premise "Grundschuld und Grundstückseigentum liegen seit dem bezeichneten Ereignis in dieser Person"
      f.groundChargeAndTitleDidUniteAtTime refs,
    f.historicallySeparate refs]
  [branch "1196-qualifying-union-occurs-only-after-an-outside-holder" refs c.id
    "Der konkret geprüften Vereinigung von Grundschuld und Grundstückseigentum geht der nachgewiesene Bestand für einen Nichteigentümer voraus."
    prior (tick f.becameUnited),
   branch "1196-deletion-claim-for-this-union-after-previous-outside-holding" (refs ++ [origin]) c.id
    "Der für diese Vereinigung geprüfte gesetzliche Löschungsanspruch trägt bei belegten weiteren Voraussetzungen."
    (.all [prior, premise "Die übrigen Voraussetzungen, Rechtsstellung und Durchsetzbarkeit des bezeichneten Löschungsanspruchs sind gesondert rechtlich geprüft"
      f.otherStatutoryRequirementsAndStandingLegallyEstablished refs])]

structure OwnerCreditorCase where
  right : EstablishedCharge
  review : Observation := .unknown
  person : String
  stillOwnerAtReviewTime : Evidence := .unknown
  alsoCreditorAtReviewTime : Evidence := .unknown
  deriving Repr

def OwnerCreditorCase.scope (f : OwnerCreditorCase) (refs : List String) : Guard :=
  .all [f.right.at f.review refs, .check "Diese Person ist als Eigentümer und möglicher Grundschuldgläubiger bezeichnet" !f.person.isEmpty,
    premise "Die bezeichnete Person ist im zeitlich geprüften Vorgang Eigentümer dieses Grundstücks" f.stillOwnerAtReviewTime refs,
    premise "Dieselbe Person ist im zeitlich geprüften Vorgang Gläubiger dieser Grundschuld" f.alsoCreditorAtReviewTime refs]

structure EnforcementPursuit where
  groundCharge : String
  parcel : String
  byOwner : String
  action : String
  legallySeeksTheOwnersOwnSatisfaction : Evidence := .unknown
  deriving Repr

def ownerEnforcementBar (f : OwnerCreditorCase) (p : EnforcementPursuit) : Branch String :=
  let c := f.right.charge
  let refs := [ownerEnforcementBarSource]
  branch "1197-owner-creditor-cannot-enforce-to-satisfy-own-right" refs c.id
    "Der Eigentümer kann die Zwangsvollstreckung aus dieser eigenen Grundschuld zum Zwecke seiner eigenen Befriedigung nicht betreiben."
    (.all [f.scope refs,
      .check "Das konkret bezeichnete Vollstreckungsbegehren bezieht sich auf diesen Eigentümer und diese Grundschuld"
        (p.groundCharge == c.id && p.parcel == c.land.id && p.byOwner == f.person && !p.action.isEmpty),
      premise "Konkrete Vollstreckung dient gerade der Befriedigung desselben Eigentümergläubigers"
        p.legallySeeksTheOwnersOwnSatisfaction refs]) (tick f.review)

inductive AdministrationDuration where
  | ended (conclusion : Observation) (legalEndFixed : Evidence)
  | ongoingThrough (knownThrough : Observation) (continuedUntilThen : Evidence)
  | unknown | disputed
  deriving Repr

structure CompulsoryAdministration where
  id : String
  parcel : String
  applicant : String
  applied : Observation := .unknown
  seized : Observation := .unknown
  thirdPartyApplicationForThisAdministration : Evidence := .unknown
  validSeizurePreciselyForCompulsoryAdministration : Evidence := .unknown
  duration : AdministrationDuration
  deriving Repr

private def CompulsoryAdministration.basis (a : CompulsoryAdministration) (f : OwnerCreditorCase) : Guard :=
  let c := f.right.charge
  let refs := [ownerInterestConditionSource]
  .all [.check "Antrag einer anderen bestimmten Person betrifft die Zwangsverwaltung für genau dieses Grundstück"
      (!a.id.isEmpty && a.parcel == c.land.id && !a.applicant.isEmpty && a.applicant != f.person),
    a.applied.seen c.asOf "Andere Person hat die Zwangsverwaltung des konkreten Grundstücks beantragt" refs,
    a.seized.seen c.asOf "Das Grundstück ist im bezeichneten Verfahren tatsächlich in Beschlag genommen" refs,
    timing "Die Beschlagnahme ist nach oder bei Stellung gerade dieses Antrags erfolgt" refs a.applied a.seized Moment.noLaterThan,
    premise "Der Antrag ist rechtlich ein Antrag einer anderen Person auf Zwangsverwaltung dieses Grundstücks"
      a.thirdPartyApplicationForThisAdministration refs,
    premise "Beschlagnahme dient rechtlich gerade der Zwangsverwaltung und ist wirksam"
      a.validSeizurePreciselyForCompulsoryAdministration refs]

private def CompulsoryAdministration.covers (a : CompulsoryAdministration) (f : OwnerCreditorCase) : Guard :=
  let refs := [ownerInterestDurationSource]
  let after := timing "Die Zwangsverwaltung mit Beschlagnahme hat beim Zinszeitpunkt bereits begonnen"
    refs a.seized f.review Moment.noLaterThan
  let within := match a.duration with
    | .ended t legal => .all [t.seen f.right.charge.asOf "Zwangsverwaltung ist mit geprüftem Ende abgeschlossen" refs,
        timing "Das rechtlich bestimmte Ende liegt nach wirksamer Beschlagnahme" refs a.seized t before,
        timing "Der Zinszeitpunkt liegt vor dem Ende der Dauer der Zwangsverwaltung" refs f.review t before,
        premise "Erfasster Abschluss des Verfahrens beendet rechtlich diese Zwangsverwaltung" legal refs]
    | .ongoingThrough through legal => .all [through.seen f.right.charge.asOf "Fortbestand der Zwangsverwaltung bis zur geprüften Grenze ist erhoben" refs,
        timing "Die Zwangsverwaltung dauert am untersuchten Zinszeitpunkt noch an" refs f.review through Moment.noLaterThan,
        premise "Das konkrete Zwangsverwaltungsverfahren dauert nachweislich bis zur genannten Grenze an" legal refs]
    | .unknown => gap "Dauer der rechtlich einschlägigen Zwangsverwaltung ist für den Zinszeitpunkt offen" refs
    | .disputed => premise "Dauer der konkret einschlägigen Zwangsverwaltung ist streitig" .disputed refs
  .all [after, within]

structure OwnerInterestCase where
  ownerCreditor : OwnerCreditorCase
  administration : Record CompulsoryAdministration := {}
  exactInterestIsOtherwiseOwedForThatMoment : Evidence := .unknown
  deriving Repr

def ownerInterestRules (f : OwnerInterestCase) : List (Branch String) :=
  let o := f.ownerCreditor
  let c := o.right.charge
  let refs := [ownerInterestConditionSource, ownerInterestDurationSource]
  let basis := f.administration.guard "Einschlägige Zwangsverwaltung auf Antrag einer anderen Person" refs
    (fun a => a.basis o)
  let during := f.administration.guard "Belegte Zwangsverwaltung erfasst den konkreten Zinszeitpunkt" refs
    (fun a => .all [a.basis o, a.covers o])
  [branch "1197-required-seizure-for-compulsory-administration-at-request-of-another" [ownerInterestConditionSource] c.id
    "Ein für den Eigentümerzins erforderlicher Beschlag zur Zwangsverwaltung auf Antrag einer anderen Person ist belegt."
    (.all [o.scope refs, basis]) (f.administration.selected.bind (fun a => tick a.seized)),
   branch "1197-owner-is-entitled-to-interest-during-the-proven-administration" refs c.id
    "Für die Grundschuld gebühren dem Eigentümer die für diesen Zeitpunkt nachgewiesenen Zinsen innerhalb der laufenden Zwangsverwaltung."
    (.all [o.scope refs, during,
      premise "Diese Grundschuldzinsen sind im konkreten Zeitabschnitt dem Grunde nach geschuldet"
        f.exactInterestIsOtherwiseOwedForThatMoment refs]) (tick o.review)]

inductive ConvertedSecurity where
  | mortgageToGroundCharge (beforeForm : ActiveSecurity) (newForm : GroundCharge)
  | groundChargeToMortgage (beforeForm : EstablishedCharge) (newForm : MortgageRef) (identifiedClaimLegallySecured : Evidence)
  deriving Repr

inductive FormChangeRestriction where
  | excluded (complete : Evidence)
  | intervening (application : Record RegisterApplication) (restriction : Record RestrictionEvent)
      (declarationCancelledBeforeRestriction : Evidence)
  | unknown | disputed
  deriving Repr

structure ConvertedRightCase where
  form : ConvertedSecurity
  transaction : AgreementFacts
  ownerAtChange : String
  creditorAtChange : String
  completed : Observation := .unknown
  legalOwnerAtChange : Evidence := .unknown
  legalCreditorAtChange : Evidence := .unknown
  remainsSameRealRightThroughChange : Evidence := .unknown
  destinationOtherwiseLegallyQualified : Evidence := .unknown
  otherBurdens : BurdensAssessment := {}
  restriction : FormChangeRestriction := .unknown
  deriving Repr

private structure FormerRight where
  right : String
  parcel : String
  asOf : Moment
  started : Observation
  compatibleTarget : Guard
  source : String
  targetName : String

private def ConvertedRightCase.context (f : ConvertedRightCase) : FormerRight :=
  match f.form with
  | .mortgageToGroundCharge s a =>
    let c := s.mortgage
    ⟨c.id, c.land.id, c.asOf, s.began,
      .all [s.guard, a.scope, .check "Hypothek und vorgesehene Grundschuld betreffen dasselbe Grundstück und denselben Bewertungsrahmen"
        (a.land.id == c.land.id && same a.asOf c.asOf)], mortgageToGroundChargeSource, "Grundschuld"⟩
  | .groundChargeToMortgage s a legalClaim =>
    let c := s.charge
    let refs := [groundChargeToMortgageSource]
    ⟨c.id, c.land.id, c.asOf, s.began,
      .all [s.scope refs, a.guard,
        .check "Grundschuld und vorgesehene Hypothek betreffen dasselbe Grundstück und denselben Bewertungsrahmen"
          (a.land.id == c.land.id && same a.asOf c.asOf),
        premise "Für die neue Hypothekenform ist die genau zugeordnete künftig gesicherte Forderung rechtlich festgestellt"
          legalClaim refs], groundChargeToMortgageSource, "Hypothek"⟩

def ConvertedRightCase.scope (f : ConvertedRightCase) : Guard :=
  let c := f.context
  let tx := f.transaction
  let refs := [c.source]
  .all [c.compatibleTarget,
    .check "Dingliche Änderung, Grundstück und die Parteien beim konkreten Wechsel sind eindeutig zugeordnet"
      (tx.operation == .changeContent c.right && tx.matter.parcel == c.parcel && tx.matter.holder == f.creditorAtChange &&
        tx.matter.other == f.ownerAtChange && !f.ownerAtChange.isEmpty && !f.creditorAtChange.isEmpty),
    tiedTick (.occurred c.asOf) (some tx.matter.asOf) "Prüfzeiten von Ausgangsrecht und Grundbuchakte stimmen überein" refs,
    premise "Diese Person ist beim Formwechsel Eigentümer des belasteten Grundstücks" f.legalOwnerAtChange refs,
    premise "Diese Person ist beim Formwechsel Gläubiger des umzuwandelnden dinglichen Rechts" f.legalCreditorAtChange refs,
    premise "Die bestehende dingliche Position trägt gerade diese Angleichung in die bezeichnete neue Rechtsform"
      f.remainsSameRealRightThroughChange refs]

private def ConvertedRightCase.restrictionsCleared (f : ConvertedRightCase) : Guard :=
  let refs := [LandRegisterTransactions.restrictionSource]
  match f.restriction with
  | .excluded e => complete "Andere beim Formwechsel maßgebliche Verfügungsbeschränkungen sind vollständig ausgeschlossen" e refs
  | .intervening app restraint cancelled =>
    let p : ProtectionFacts := ⟨.bilateral f.transaction, app, restraint, cancelled⟩
    .all [(LandRegisterTransactions.dispositionProtectionRule p).guard,
      fromTick (tick f.completed) refs "Zeitbezug einer Beschränkung zu diesem Formwechsel" (fun t =>
        restraint.guard "Beschränkung in dieser Grundakte" refs (fun r => .check "Beschränkung ist beim Formwechsel bereits relevant"
          (r.observation.atTime ≤ t)))]
  | .unknown => gap "Weitere relevante Verfügungsbeschränkungen beim Formwechsel" refs
  | .disputed => premise "Verfügungsbeschränkung beim Formwechsel ist streitig" .disputed refs

def groundChargeConversionRules (f : ConvertedRightCase) : List (Branch String) :=
  let c := f.context
  let refs := [c.source]
  let concurrence := LandRegisterTransactions.contentChangeWithThirdRightsRule f.transaction f.otherBurdens
  [branch "1198-type-of-existing-real-right-may-be-converted" refs c.right
    s!"Die bezeichnete dingliche Position kann in die Rechtsform {c.targetName} umgewandelt werden."
    f.scope,
   branch "1198-conversion-effective-with-agreement-and-registration" (refs ++ [LandRegisterTransactions.contentSource]) c.right
    s!"Die bezeichnete dingliche Position ist durch den belegten Vollzug in die Rechtsform {c.targetName} umgewandelt."
    (.all [f.scope, concurrence.guard, f.restrictionsCleared,
      timing "Die dingliche Ausgangsposition besteht bereits vor dem geprüften Vollzug" refs c.started f.completed before,
      tiedTick f.completed concurrence.eventAt "Vollzug und Wirkungseintritt beruhen auf derselben Einigungs- und Registerakte" refs,
      premise "Die neue Rechtsform ist nach dem konkreten Registerinhalt und den weiteren Rechtsvoraussetzungen wirksam geworden"
        f.destinationOtherwiseLegallyQualified refs]) (tick f.completed)]

structure ConversionRankReview where
  otherRight : String
  holder : String
  parcel : String
  againstEarlierRight : String
  rank : MortgageSpecialFormsAndGroundCharge.NeighborRank
  exactRankAndExistenceLegallyEstablished : Evidence := .unknown
  deriving Repr

def conversionRankRule (f : ConvertedRightCase) (r : ConversionRankReview) : Branch String :=
  let c := f.context
  let refs := [conversionRankSource]
  let rank := match r.rank with
    | .equal | .later => Guard.top
    | .prior => Guard.bottom
    | .unknown => gap "Relativer Rang des weiteren Rechts beim konkret bezeichneten Formwechsel" refs
    | .disputed => premise "Relativer Rang des weiteren Rechts ist streitig" .disputed refs
  branch "1198-equal-or-lower-ranked-party-need-not-consent-as-such" refs r.otherRight
    "Zustimmung ist für diesen Formwechsel allein aus der gleich- oder nachrangigen Rechtsstellung nicht erforderlich."
    (.all [f.scope,
      .check "Weiteres Recht ist genau diesem Grundstück und der Rangfrage des geprüften Ausgangsrechts zugeordnet"
        (!r.otherRight.isEmpty && r.otherRight != c.right && !r.holder.isEmpty && r.parcel == c.parcel && r.againstEarlierRight == c.right),
      rank, premise "Weiteres Recht und genauer Rang im Verhältnis zur geprüften Hypothek oder Grundschuld sind belegt"
        r.exactRankAndExistenceLegallyEstablished refs])


private def day (month : Std.Time.Month.Ordinal) (value : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip 2028 month value, 0⟩
private def happened (month : Std.Time.Month.Ordinal) (value : Std.Time.Day.Ordinal) : Observation := .occurred (day month value)
private def stamp (when : Moment) : Tick := when.tick?.getD 0
private def act (name : String) (when : Moment) : Occurrence := ⟨name, stamp when, .yes⟩
private def saved (a : α) : Record α := ⟨some a, .yes⟩
private def pick (rules : List (Branch String)) (id subject : String) : Option (Branch String) :=
  rules.find? fun b => b.id == id && b.subject == subject
private def has (rules : List (Branch String)) (id subject : String) : Bool :=
  ((pick rules id subject).map (·.supported)).getD false
private def refutes (rules : List (Branch String)) (id subject : String) : Bool :=
  ((pick rules id subject).map (·.guard.established false)).getD false
private def isOpen (rules : List (Branch String)) (id subject : String) : Bool :=
  ((pick rules id subject).map (fun b => !b.supported && !(b.guard.established false))).getD false
private def effect (rules : List (Branch String)) (id subject : String) : Option Tick := (pick rules id subject).bind (·.eventAt)

private def now := day 11 20
private def land : Possession.Thing := ⟨"Flurstück R18", .land⟩
private def owner := "Nina"
private def creditor := "Drittfonds B"
private def formerCreditor := "Altbank A"
private def registry := "Grundbuchamt V"
private def moneyClaim := "Darlehensforderung F1"
private def g : GroundCharge := ⟨"Grundschuld G4", land, owner, creditor, ⟨18000000, "Cent"⟩, now, .yes, .yes⟩
private def standing : EstablishedCharge := ⟨g, .separatelyProved (happened 1 4) .yes, .yes⟩
private def securedMoney : GroundChargePurpose := .securesMonetaryClaim moneyClaim .yes
private def securedNonMoney : GroundChargePurpose := .securesNonMonetaryClaim "Übereignungsanspruch U1" .yes
private def agreement : SecurityAgreement := ⟨"Sicherungszweckerklärung S", g.id, land.id, owner, formerCreditor, moneyClaim,
  happened 1 12, .yes, .yes⟩
private def sale : GroundChargeTransfer := ⟨"Übertragung U", g.id, land.id, formerCreditor, creditor,
  happened 4 14, .yes, .yes⟩
private def earlyDefense : DefenseCase :=
  { right := standing, transfer := sale, purpose := securedMoney, id := "Einrede EA", byOwner := owner, againstCreditor := creditor
    raised := happened 5 29, basis := .alreadyArisingFromSecurityAgreement agreement (happened 3 23)
    ownerWhenRaised := .yes, acquirerHoldsRightWhenRaised := .yes, defenseAvailableAgainstThisRightWhenRaised := .yes }
private def lateDefense : DefenseCase := { earlyDefense with basis := .subsequentlyArisingFromSecurityAgreement agreement (happened 4 15) }
private def relayDefense : DefenseCase := { earlyDefense with
  basis := .alreadyArisingFromSecurityAgreement { agreement with formerCreditor := "Erste Gläubigerin Hilda" } (happened 3 23)
  earlierCreditorInSameAcquisitionChain := .yes }
private def alternateDefense : DefenseCase := { earlyDefense with basis := .outsideSecurityAgreement "Andere Rechtsbeziehung zum früheren Gläubiger" .yes }
private def interestEntry : GroundChargeInterestReview := ⟨standing, ⟨4, 1⟩, .yes, .registerInterestRate⟩

private def ownerNotice : GroundChargeNotice := ⟨"Kündigung N", g.id, land.id, owner, creditor, .owner, happened 4 15, .yes, .yes, .yes⟩
private def creditorNotice : GroundChargeNotice :=
  { ownerNotice with declarant := creditor, toParty := owner, role := .creditor }
private def statutoryMaturity : CapitalMaturityCase := ⟨standing, securedMoney, .statutory .yes, saved ownerNotice, .yes⟩
private def specifiedDeviation : CapitalDeparture :=
  ⟨"Registrierte abweichende Bestimmung R", g.id, land.id, .otherNoticePeriod 2, .yes, .yes⟩
private def briefMaturity := { statutoryMaturity with purpose := securedNonMoney, terms := .differs specifiedDeviation }
private def beforeMaturity : CapitalMaturityCase := { statutoryMaturity with right := { standing with charge := { g with asOf := day 10 15 } } }
private def withOtherTrigger : CapitalMaturityCase := { briefMaturity with
  terms := .differs { specifiedDeviation with
    trigger := .legallyDifferentTrigger "Bestandskraft des zugeordneten Feststellungsbeschlusses" (happened 7 11) .yes }
  notice := ⟨none, .yes⟩ }

private def registryPayment : PaymentPlaceCase := ⟨standing, .principal, .yes, registry, "Sitz V", .yes, .statutory .yes⟩
private def specifiedPayment : PaymentPlaceCase := { registryPayment with
  terms := .altered ⟨"Grundschuldinhalt über Zahlungsort Z", "Ort Z", g.id, land.id, .yes⟩ }
private def issuedBearer : GroundChargeLetter := ⟨standing, "Grundschuldbrief U", .bearer, happened 2 20, .yes⟩
private def legitimateHolder : BearerLetterPosition := ⟨issuedBearer.letter, g.id, "Inhaber Hilde", happened 2 25, .yes, .yes, .yes⟩

private def selfId := "Bestellung Eigentümergrundschuld R"
private def self : OwnerChargeCreation :=
  { id := selfId, charge := g, registry, competentRegistry := .yes
    declaration := ⟨g.id, land.id, "Frühere Eigentümerin Alice", "Frühere Eigentümerin Alice", registry, happened 4 4, .yes, .yes, .yes⟩
    registration := saved ⟨act "Eigentümergrundschuld im Grundbuch eingetragen" (day 4 15), selfId, registry, .entry, .yes⟩
    completed := happened 4 15, qualifiedOtherConditions := .yes, declarationContinuesAtCompletion := .yes
    restriction := .excluded .yes }
private def applying : RegisterApplication := ⟨act "Eintragungsantrag für die Eigentümergrundschuld" (day 4 5), self.id, registry, .entry, .yes⟩
private def restraint : RestrictionEvent := ⟨act "Verfügungsbeschränkung" (day 4 10), self.id, self.declaration.declaringOwner, .yes⟩
private def selfWithRestriction : OwnerChargeCreation :=
  { self with restriction := .intervening (saved applying) (saved restraint) .no }
private def selfWithLateApplication : OwnerChargeCreation :=
  { self with restriction := .intervening (saved { applying with observation := act "Verspäteter Antrag" (day 4 11) }) (saved restraint) .no }

private def priorHolding : EarlierSeparateHolding := ⟨g.id, land.id, "Damals Eigentümer Otto", "Damals Gläubiger Albrecht", happened 3 5, .yes⟩
private def deletion : OwnerUnionDeletionCase := ⟨standing, "Rechtsvereinigung A", owner, happened 7 12,
  "Nachrangige Bank R", .rankClaimOfAnotherMortgage, .yes, .earlierExternalCreditor priorHolding, .yes⟩
private def directlyQualifiedDeletion : OwnerUnionDeletionCase := { deletion with provenance := .claimRegardingThisEncumbrance }

private def ownHeld : OwnerCreditorCase := ⟨standing, happened 6 1, "Eigentümergläubiger Piet", .yes, .yes⟩
private def enforce : EnforcementPursuit := ⟨g.id, land.id, ownHeld.person, "Begehren auf Zwangsvollstreckung V", .yes⟩
private def administration : CompulsoryAdministration := ⟨"Zwangsverwaltung Z", land.id, "Ein anderer Gläubiger Lea",
  happened 5 1, happened 5 10, .yes, .yes, .ended (happened 9 1) .yes⟩
private def ownerInterest : OwnerInterestCase := ⟨ownHeld, saved administration, .yes⟩
private def afterAdministration : OwnerInterestCase := { ownerInterest with ownerCreditor := { ownHeld with review := happened 9 1 } }
private def beforeAdministration : OwnerInterestCase := { ownerInterest with ownerCreditor := { ownHeld with review := happened 5 3 } }

private def m : MortgageRef := ⟨"Hypothek H0", land, owner, creditor, "gesicherte Forderung F10", .yes, now⟩
private def originalHypothek : ActiveSecurity := ⟨m, happened 1 7, .yes, .yes⟩
private def changeTransaction (previous : String) : AgreementFacts :=
  let matter : LandRegisterTransactions.Matter := ⟨"Umwandlung W", land.id, creditor, owner, registry, .yes, stamp now⟩
  let operation : LandRegisterTransactions.Operation := .changeContent previous
  { matter, operation
    agreement := saved ⟨act "Dingliche Einigung über die Umwandlung" (day 8 1), matter.id, operation, creditor, owner, .yes, .yes⟩
    registration := saved ⟨act "Neue dingliche Form eingetragen" (day 8 15), matter.id, registry, .entry, .yes⟩
    statuteOtherwiseProvides := .no, agreementContinuingAtCompletion := .yes }
private def toGround : ConvertedRightCase := ⟨.mortgageToGroundCharge originalHypothek g, changeTransaction m.id,
  owner, creditor, happened 8 15, .yes, .yes, .yes, .yes, ⟨[], .yes⟩, .excluded .yes⟩
private def toMortgage : ConvertedRightCase := { toGround with
  form := .groundChargeToMortgage standing m .yes
  transaction := changeTransaction g.id }
private def ownerRank : ConversionRankReview := ⟨"Weiteres Recht W", "Berechtigte Bianca", land.id, m.id, .later, .yes⟩
private def coveredThirdRight : LandRegisterTransactions.ThirdBurden := {
  right := "Eigenständiges Pfandrecht an der umzuwandelnden Hypothek"
  holder := "Dritte Dina"
  position := .directlyOnRight
  burdenExistsForThisDisposition := .yes
  consent := ⟨none, .yes⟩ }
private def missingThirdConsent := { toGround with otherBurdens := ⟨[coveredThirdRight], .yes⟩ }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
theorem analogousApplicationKeepsEnforcementIndependentOfClaimTransfer :
    has (mortgageAnalogyRules standing .propertySatisfactionUnder1147)
      "1192-mortgage-rule-applies-by-analogy-for-the-identified-question" g.id = true ∧
    refutes (mortgageAnalogyRules standing .mandatoryTransferWithDebtUnder1153)
      "1192-mortgage-rule-applies-by-analogy-for-the-identified-question" g.id = true ∧
    has (mortgageAnalogyRules standing .mandatoryTransferWithDebtUnder1153)
      "1192-accessoriness-excludes-this-mortgage-rule-for-ground-charge" g.id = true ∧
    isOpen (mortgageAnalogyRules standing (.otherIdentifiedMortgageRule "Gesondert bezeichnete Hypothekenvorschrift" .unknown))
      "1192-mortgage-rule-applies-by-analogy-for-the-identified-question" g.id = true ∧
    (interestAnalogyRule interestEntry).supported = true ∧
    !(interestAnalogyRule { interestEntry with interestSpecifiedUnderThisCharge := .no }).supported = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2700000 in
theorem securityAgreementDefensesRetainBothTimesAndRequireTheirOwnProvenance :
    has (defenseRules earlyDefense) "1192-security-agreement-defense-can-be-raised-against-this-transferee" (g.id ++ ", " ++ earlyDefense.id) = true ∧
    has (defenseRules lateDefense) "1192-1157-sentence-2-does-not-defeat-this-security-defense" (g.id ++ ", " ++ earlyDefense.id) = true ∧
    has (defenseRules relayDefense) "1192-1157-sentence-2-does-not-defeat-this-security-defense" (g.id ++ ", " ++ earlyDefense.id) = true ∧
    isOpen (defenseRules { relayDefense with earlierCreditorInSameAcquisitionChain := .unknown })
      "1192-1157-sentence-2-does-not-defeat-this-security-defense" (g.id ++ ", " ++ earlyDefense.id) = true ∧
    refutes (defenseRules { earlyDefense with basis := .subsequentlyArisingFromSecurityAgreement agreement (happened 3 23) })
      "1192-security-agreement-defense-can-be-raised-against-this-transferee" (g.id ++ ", " ++ earlyDefense.id) = true ∧
    refutes (defenseRules alternateDefense) "1192-1157-sentence-2-does-not-defeat-this-security-defense" (g.id ++ ", " ++ earlyDefense.id) = true ∧
    has (defenseRules alternateDefense) "1192-1157-remains-unaffected-for-other-defenses" (g.id ++ ", " ++ earlyDefense.id) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3800000 in
theorem capitalMaturityChecksBilateralNoticeWaitingAndMoneySecurity :
    has (capitalMaturityRules statutoryMaturity) "1193-statutory-capital-due-after-notice-and-six-months" g.id = true ∧
    (effect (capitalMaturityRules statutoryMaturity) "1193-statutory-capital-due-after-notice-and-six-months" g.id == tick (happened 10 16)) = true ∧
    has (capitalMaturityRules { statutoryMaturity with notice := saved creditorNotice })
      "1193-notice-may-be-given-by-owner-or-creditor" g.id = true ∧
    refutes (capitalMaturityRules beforeMaturity) "1193-statutory-capital-due-after-notice-and-six-months" g.id = true ∧
    refutes (capitalMaturityRules { statutoryMaturity with notice := ⟨none, .yes⟩ })
      "1193-statutory-capital-due-after-notice-and-six-months" g.id = true ∧
    has (capitalMaturityRules { statutoryMaturity with terms := .unknown }) "1193-statutory-capital-due-after-notice-and-six-months" g.id = true ∧
    has (capitalMaturityRules { statutoryMaturity with terms := .differs specifiedDeviation }) "1193-money-claim-security-forbids-this-departure" g.id = true ∧
    refutes (capitalMaturityRules { statutoryMaturity with terms := .differs specifiedDeviation }) "1193-capital-due-after-permitted-different-notice-period" g.id = true ∧
    has (capitalMaturityRules briefMaturity) "1193-capital-due-after-permitted-different-notice-period" g.id = true ∧
    has (capitalMaturityRules withOtherTrigger) "1193-capital-due-on-other-legally-permitted-trigger" g.id = true ∧
    isOpen (capitalMaturityRules { briefMaturity with purpose := .unknown }) "1193-capital-due-after-permitted-different-notice-period" g.id = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem paymentPlaceAndBearerLetterKeepTheirObjectsSeparate :
    has (paymentPlaceRules registryPayment) "1194-exact-component-payable-at-seat-of-competent-registry" g.id = true ∧
    has (paymentPlaceRules { registryPayment with component := .ancillary }) "1194-exact-component-payable-at-seat-of-competent-registry" g.id = true ∧
    has (paymentPlaceRules { specifiedPayment with component := .interest }) "1194-the-exact-component-is-payable-at-the-other-fixed-place" g.id = true ∧
    refutes (paymentPlaceRules specifiedPayment) "1194-exact-component-payable-at-seat-of-competent-registry" g.id = true ∧
    has (bearerLetterRules issuedBearer legitimateHolder) "1195-ground-charge-issued-with-a-bearer-letter" g.id = true ∧
    has (bearerLetterRules issuedBearer legitimateHolder) "1195-this-bearer-letter-supports-specified-holder-position-under-793" issuedBearer.letter = true ∧
    refutes (bearerLetterRules issuedBearer { legitimateHolder with letter := "Anderer Brief" })
      "1195-this-bearer-letter-supports-specified-holder-position-under-793" issuedBearer.letter = true ∧
    refutes (bearerLetterRules { issuedBearer with form := .named } legitimateHolder)
      "1195-bearer-bond-rules-correspondingly-apply-to-this-letter" issuedBearer.letter = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem ownerGroundChargeRequiresTheSameOwnerAndAnEffectiveRegistryRecord :
    has (ownerCreationRules self) "1196-owner-ground-charge-constituted-by-declaration-and-entry" g.id = true ∧
    has (ownerCreationRules selfWithRestriction) "1196-878-protects-the-specific-owner-ground-charge-creation" g.id = true ∧
    refutes (ownerCreationRules selfWithLateApplication) "1196-878-protects-the-specific-owner-ground-charge-creation" g.id = true ∧
    refutes (ownerCreationRules { self with declaration := { self.declaration with registrationFor := owner } })
      "1196-owner-ground-charge-constituted-by-declaration-and-entry" g.id = true ∧
    refutes (ownerCreationRules { self with registration := ⟨none, .yes⟩ })
      "1196-owner-ground-charge-constituted-by-declaration-and-entry" g.id = true ∧
    has (ownerUnionDeletionRules deletion) "1196-deletion-claim-for-this-union-after-previous-outside-holding" g.id = true ∧
    has (ownerUnionDeletionRules directlyQualifiedDeletion) "1196-deletion-claim-for-this-union-after-previous-outside-holding" g.id = true ∧
    refutes (ownerUnionDeletionRules { deletion with history := .continuouslyHeldOnlyByOwners .yes })
      "1196-qualifying-union-occurs-only-after-an-outside-holder" g.id = true ∧
    refutes (ownerUnionDeletionRules { deletion with history := .earlierExternalCreditor { priorHolding with atTime := happened 8 1 } })
      "1196-qualifying-union-occurs-only-after-an-outside-holder" g.id = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2900000 in
theorem ownerEnforcementAndInterestDependOnDifferentPurposesAndTimes :
    (ownerEnforcementBar ownHeld enforce).supported = true ∧
    (ownerEnforcementBar ownHeld { enforce with legallySeeksTheOwnersOwnSatisfaction := .no }).guard.established false = true ∧
    has (ownerInterestRules ownerInterest) "1197-owner-is-entitled-to-interest-during-the-proven-administration" g.id = true ∧
    refutes (ownerInterestRules afterAdministration) "1197-owner-is-entitled-to-interest-during-the-proven-administration" g.id = true ∧
    refutes (ownerInterestRules beforeAdministration) "1197-owner-is-entitled-to-interest-during-the-proven-administration" g.id = true ∧
    refutes (ownerInterestRules { ownerInterest with administration := saved { administration with applicant := ownHeld.person } })
      "1197-required-seizure-for-compulsory-administration-at-request-of-another" g.id = true ∧
    isOpen (ownerInterestRules { ownerInterest with administration := saved { administration with duration := .unknown } })
      "1197-owner-is-entitled-to-interest-during-the-proven-administration" g.id = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2900000 in
theorem bothDirectionConversionsRequireCompletionAndPreserveIndependentConsents :
    has (groundChargeConversionRules toGround) "1198-conversion-effective-with-agreement-and-registration" m.id = true ∧
    has (groundChargeConversionRules toMortgage) "1198-conversion-effective-with-agreement-and-registration" g.id = true ∧
    isOpen (groundChargeConversionRules { toMortgage with form := .groundChargeToMortgage standing m .unknown })
      "1198-type-of-existing-real-right-may-be-converted" g.id = true ∧
    refutes (groundChargeConversionRules { toGround with transaction := { toGround.transaction with registration := ⟨none, .yes⟩ } })
      "1198-conversion-effective-with-agreement-and-registration" m.id = true ∧
    (conversionRankRule toGround ownerRank).supported = true ∧
    (conversionRankRule toGround { ownerRank with rank := .prior }).guard.established false = true ∧
    refutes (groundChargeConversionRules missingThirdConsent) "1198-conversion-effective-with-agreement-and-registration" m.id = true := by decide

private def demo (id description : String) (findings : List (Branch String)) (issues : List String := []) : PackageCase :=
  { id := "HG-" ++ id, description, findings, asOf := some (stamp now), issues }

def package : Package where
  id := "ground-charge-effects"
  title := "Entsprechende Anwendung, Fälligkeit, Eigentümergrundschuld und Umwandlung nach §§ 1192–1198 BGB"
  cases := [
    demo "1192-ENFORCEMENT-MODE-COMPATIBLE" "Befriedigung aus dem Grundstück ist bei einer bestehenden Grundschuld geprüft. § 1147 bezeichnet hierfür entsprechend den Vollstreckungsweg."
      (mortgageAnalogyRules standing .propertySatisfactionUnder1147),
    demo "1192-ACCESSORY-COUPLING-DOES-NOT-APPLY" "Der gewöhnliche Forderungsübergang wird darauf geprüft, ob er kraft § 1153 die von der Forderung unabhängige Grundschuld überträgt."
      (mortgageAnalogyRules standing .mandatoryTransferWithDebtUnder1153),
    demo "1192-ANALOGUE-SCOPE-OPEN" "Die Hypothekenvorschrift ist im Fall benannt. Ob ihre Voraussetzungen und Reichweite mit einer Grundschuld vereinbar sind, bedarf weiterer Belege."
      (mortgageAnalogyRules standing (.otherIdentifiedMortgageRule "Gesondert bezeichnete Hypothekenvorschrift" .unknown)),
    demo "1192-EXISTING-SECURITY-AGREEMENT-DEFENSE" "Die Einrede entsteht im März aus der Sicherungsvereinbarung mit der Altbank. Nach dem Erwerb im April erhebt die Eigentümerin sie gegenüber dem Erwerber."
      (defenseRules earlyDefense),
    demo "1192-DEFENSE-ARISES-AFTER-ACQUISITION" "Die Einredevoraussetzung tritt erst im April nach dem Erwerb ein. Ihre Rechtsgrundlage bleibt der Sicherungsvertrag mit der früheren Gläubigerin."
      (defenseRules lateDefense),
    demo "1192-DEFENSE-AGAINST-A-FURTHER-ACQUIRER" "Die erste Gläubigerin schließt den Sicherungsvertrag. Eine gesondert belegte Gläubigerkette verbindet sie mit dem nächsten Erwerber."
      (defenseRules relayDefense),
    demo "1192-ACQUISITION-CHAIN-OPEN" "Ein Vertrag mit einer anderen früheren Gläubigerin ist nachweisbar. Ihr Bezug zur geprüften Erwerbskette bleibt offen."
      (defenseRules { relayDefense with earlierCreditorInSameAcquisitionChain := .unknown }),
    demo "1192-DEFENSE-OUTSIDE-SECURITY-CONTRACT" "Für die mögliche Einrede ist eine andere Rechtsbeziehung zum früheren Gläubiger konkret belegt."
      (defenseRules alternateDefense),
    demo "1192-SPECIFIED-MORTGAGE-INTEREST-RULE" "Die Grundschuld trägt rechtlich bestimmte Zinsen. Geprüft ist nur die entsprechende Vorschrift für den Zinssatz bei der Eintragung."
      [interestAnalogyRule interestEntry],
    demo "1192-INTEREST-AS-CONTENT-OPEN" "Die Zinssatzakte ist vorhanden. Ob sie gerade die Kosten dieses dinglichen Rechts bestimmt, bleibt rechtlich offen."
      [interestAnalogyRule { interestEntry with interestSpecifiedUnderThisCharge := .unknown }],
    demo "1193-OWNER-NOTICE-AND-SIX-MONTHS" "Die Eigentümerin kündigt wirksam am 15. April. Mit Ablauf des 15. Oktober ist die Sechsmonatsfrist gewahrt."
      (capitalMaturityRules statutoryMaturity),
    demo "1193-CREDITOR-ENTITLED-TO-NOTICE" "Der Gläubiger richtet die gesetzlich vorgesehene Kündigung an die für das Recht maßgebliche Eigentümerin."
      (capitalMaturityRules { statutoryMaturity with notice := saved creditorNotice }),
    demo "1193-SIX-MONTHS-STILL-RUNNING" "Das Kapital wird noch am letzten Tag der laufenden Sechsmonatsfrist geprüft."
      (capitalMaturityRules beforeMaturity),
    demo "1193-NO-RECEIVED-NOTICE" "Die Grundschuld besteht. Die geprüfte Akte schließt eine zugegangene Kündigung aus."
      (capitalMaturityRules { statutoryMaturity with notice := ⟨none, .yes⟩ }),
    demo "1193-MONEY-SECURITY-PREVENTS-DEPARTURE" "Eine verkürzte Frist ist vereinbart. Die Grundschuld dient zur Sicherung einer Geldforderung."
      (capitalMaturityRules { statutoryMaturity with terms := .differs specifiedDeviation }),
    demo "1193-MONEY-SECURITY-USES-STATUTE-WITH-OPEN-TERMS" "Geldsicherungszweck und Zugang sind belegt. Besonders vereinbarte Fälligkeitsbestimmungen sind nicht vollständig erhoben."
      (capitalMaturityRules { statutoryMaturity with terms := .unknown }),
    demo "1193-OTHER-CLAIM-ALLOWS-SPECIFIC-DEPARTURE" "Die Grundschuld sichert nachweislich einen nicht auf Geld gerichteten Anspruch. Die wirksame Bestimmung sieht zwei Monate nach Kündigung vor."
      (capitalMaturityRules briefMaturity),
    demo "1193-DIFFERENT-NON-NOTICE-TRIGGER" "Bei einer zulässigen Abweichung ist die rechtlich bestätigte Bestandskraft des zugeordneten Beschlusses der festgelegte Auslöser."
      (capitalMaturityRules withOtherTrigger),
    demo "1193-MONEY-SECURITY-CLASSIFICATION-OPEN" "Die abweichende Bestimmung ist bestimmt. Ob sie eine Geldforderung sichert, muss noch geprüft werden."
      (capitalMaturityRules { briefMaturity with purpose := .unknown }),
    demo "1194-REGISTRY-SEAT-COMPONENTS" "Kapital, Zinsen und eine weitere geschuldete Nebenleistung haben im Fall denselben gesetzlichen Zahlungsort am Grundbuchamtsitz."
      (paymentPlaceRules registryPayment ++ paymentPlaceRules { registryPayment with component := .interest } ++
        paymentPlaceRules { registryPayment with component := .ancillary }),
    demo "1194-OTHER-PLACE-FIXED-FOR-THIS-INTEREST" "Die zugrunde gelegte wirksame Abrede bestimmt für die Zinsleistung einen abweichenden Ort."
      (paymentPlaceRules { specifiedPayment with component := .interest }),
    demo "1194-PAYMENT-PLACE-OPEN" "Für die konkret geschuldete Leistung ist eine besondere Ortsbestimmung noch nicht vollständig beurteilt."
      (paymentPlaceRules { registryPayment with terms := .unknown }),
    demo "1195-BEARER-LETTER-AND-ENTITLED-HOLDER" "Der Grundschuldbrief ist wirksam auf den Inhaber ausgestellt. Erwerb, Inhaberschaft und Verfügungsberechtigung an dem Brief sind im geprüften Umfang belegt."
      (bearerLetterRules issuedBearer legitimateHolder),
    demo "1195-NAMED-LETTER-OUTSIDE-REFERENCE" "Die vorgelegte Urkunde ist nach Bestätigung auf eine namentlich bestimmte Person ausgestellt."
      (bearerLetterRules { issuedBearer with form := .named } legitimateHolder),
    demo "1195-HOLDER-OF-ANOTHER-LETTER" "Die Grundschuld mit Inhaberbrief ist festgestellt. Der behauptete Inhaberbeleg bezeichnet einen anderen Brief."
      (bearerLetterRules issuedBearer { legitimateHolder with letter := "Anderer Brief" }),
    demo "1196-OWNER-ESTABLISHES-CHARGE-FOR-SELF" "Historische Eigentümerin Alice erklärt die Eintragung für sich beim zuständigen Amt. Die dazugehörige Eintragung ist nachgewiesen."
      (ownerCreationRules self),
    demo "1196-REGISTRY-ENTRY-ABSENT" "Die Eigentümererklärung trägt. Die konkret dazugehörige Eintragung blieb nach vollständiger Prüfung aus."
      (ownerCreationRules { self with registration := ⟨none, .yes⟩ }),
    demo "1196-DECLARES-FOR-ANOTHER-PERSON" "Die geplante Eintragung wird für eine andere Person als die erklärende Eigentümerin beantragt."
      (ownerCreationRules { self with declaration := { self.declaration with registrationFor := owner } }),
    demo "1196-APPLICATION-PRECEDES-RESTRICTION" "Bindende Erklärung und Antrag liegen vor der konkreten Verfügungsbeschränkung. Die zur Erklärung gehörende Eintragung folgt."
      (ownerCreationRules selfWithRestriction),
    demo "1196-APPLICATION-FOLLOWS-RESTRICTION" "Die bindende Erklärung geht der Beschränkung voraus. Der Antrag ist dagegen erst nach der Beschränkung gestellt."
      (ownerCreationRules selfWithLateApplication),
    demo "1196-UNION-AFTER-HISTORICAL-OUTSIDE-CREDITOR" "Die Grundschuld stand zunächst nachweislich einer anderen Person als dem damaligen Eigentümer zu. Danach vereinigt sie sich mit dem Eigentum."
      (ownerUnionDeletionRules deletion),
    demo "1196-THIS-ENCUMBRANCE-DELETION-ON-A-PROVEN-UNION" "Die besondere Grenze des § 1196 Abs. 3 wird für den konkret bezeichneten Löschungsanspruch nach § 1179b geprüft."
      (ownerUnionDeletionRules directlyQualifiedDeletion),
    demo "1196-CONTINUOUS-OWNERS-HOLDING" "Vor der geprüften Vereinigung ist nach vollständiger Erhebung kein vom jeweiligen Eigentümer verschiedener Inhaber festgestellt."
      (ownerUnionDeletionRules { deletion with history := .continuouslyHeldOnlyByOwners .yes }),
    demo "1196-PRIOR-HOLDER-CHRONOLOGY-REVERSED" "Das behauptete Ereignis des Fremdinhabers liegt erst nach der konkret geprüften Vereinigung."
      (ownerUnionDeletionRules { deletion with history := .earlierExternalCreditor { priorHolding with atTime := happened 8 1 } }),
    demo "1197-OWN-SATISFACTION-BARRED" "Der Eigentümer ist zugleich Gläubiger derselben Grundschuld und will Zwangsvollstreckung zur eigenen Befriedigung betreiben."
      [ownerEnforcementBar ownHeld enforce],
    demo "1197-DIFFERENT-ENFORCEMENT-PURPOSE" "Für das konkrete Begehren ist die eigene Befriedigung ausdrücklich ausgeschlossen. Sonstige Regeln zur Vollstreckung sind gesondert."
      [ownerEnforcementBar ownHeld { enforce with legallySeeksTheOwnersOwnSatisfaction := .no }],
    demo "1197-INTEREST-DURING-ADMINISTRATION-OF-ANOTHER" "Ein anderer Gläubiger beantragt Zwangsverwaltung. Die Zinszeit liegt nach der tatsächlichen Beschlagnahme und vor der Beendigung."
      (ownerInterestRules ownerInterest),
    demo "1197-INTEREST-AT-END-OF-ADMINISTRATION" "Die beanspruchte Zeitmarke ist der wirksam festgestellte Beginn des Zeitraums nach Ende der Verwaltung."
      (ownerInterestRules afterAdministration),
    demo "1197-INTEREST-BEFORE-SEIZURE" "Der Antrag ist gestellt. Die geprüfte Zinszeit liegt noch vor dem tatsächlichen Beschlag."
      (ownerInterestRules beforeAdministration),
    demo "1197-OWNER-IS-APPLICANT" "Die Zwangsverwaltung wird von derselben Person beantragt, die als Eigentümergläubiger Zinsen beansprucht."
      (ownerInterestRules { ownerInterest with administration := saved { administration with applicant := ownHeld.person } }),
    demo "1197-ADMINISTRATION-DURATION-OPEN" "Der Beschlag zur Zwangsverwaltung auf Antrag einer anderen Person ist belegt. Der Fortbestand zur einschlägigen Zeit ist noch offen."
      (ownerInterestRules { ownerInterest with administration := saved { administration with duration := .unknown } }),
    demo "1198-MORTGAGE-TO-GROUND-CHARGE" "Die Parteien einigen sich über die Umwandlung einer vorhandenen Hypothek in eine Grundschuld. Das Grundbuch weist die vollzogene Änderung aus."
      (groundChargeConversionRules toGround),
    demo "1198-GROUND-CHARGE-TO-MORTGAGE" "Bei der Umwandlung in die Hypothekenform ist die künftig durch die Hypothek gesicherte Forderung rechtlich festgestellt und derselben dinglichen Position zugeordnet."
      (groundChargeConversionRules toMortgage),
    demo "1198-TARGET-CLAIM-OPEN" "Die geplante neue Hypothekenform ist bezeichnet. Die konkrete Zuordnung zu einer rechtlich erfassten Forderung bleibt offen."
      (groundChargeConversionRules { toMortgage with form := .groundChargeToMortgage standing m .unknown }),
    demo "1198-MISSING-ENTRY" "Die dingliche Einigung ist festgestellt. Die Eintragung der konkret vorgesehenen neuen Rechtsform ist erwiesenermaßen ausgeblieben."
      (groundChargeConversionRules { toGround with transaction := { toGround.transaction with registration := ⟨none, .yes⟩ } }),
    demo "1198-EQUAL-AND-LOWER-RANK" "Geprüft sind ein gleichrangiges und ein nachrangiges Recht am selben Grundstück."
      [conversionRankRule toGround { ownerRank with otherRight := "Gleichrangiges Recht", rank := .equal }, conversionRankRule toGround ownerRank],
    demo "1198-HIGHER-RANK" "Das konkret bezeichnete Recht ist im Rang höher. Die Ausnahme für Rechte gleichen oder nachstehenden Ranges erfasst es nicht."
      [conversionRankRule toGround { ownerRank with rank := .prior }],
    demo "1198-ANOTHER-ROLE-REQUIRES-CONSENT" "Die Zustimmung aus bloßer Nachrangigkeit ist entbehrlich. Ein eigenständiges Recht an der tatsächlich zu ändernden dinglichen Position unterliegt separat § 876."
      (groundChargeConversionRules missingThirdConsent ++ [conversionRankRule missingThirdConsent ownerRank])]

end GermanLegalLean.BGB.GroundChargeEffects
