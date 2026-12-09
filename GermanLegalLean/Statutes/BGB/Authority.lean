import GermanLegalLean.Core

/-!
# Ermächtigungen nach §§ 112 und 113 BGB

Eine Spur bezeichnet je Rechtsgrund eine konkrete Ermächtigung. Sie enthält
höchstens eine ausgewählte Rücknahme und bei § 113 eine Einschränkung.
Die Zeitmarken geben eine feststehende Reihenfolge vor. Zeitlich aufeinander
folgende Ereignisse haben verschiedene Marken. Bei unklarer Reihenfolge
bleibt die Zeitmarke offen. Eine neue Erteilung nach einer Rücknahme ist
ein weiterer Ermächtigungsverlauf.

Welche Erklärungen in der konkreten Konstellation im Übrigen wirksam sind,
wer vertreten darf und ob ein bestimmtes Geschäft familiengerichtlicher
Genehmigung bedarf, sind Fallprämissen. Das Gericht entscheidet im Modell
mit der rechtlich vorgegebenen zeitlichen Wirkung.
-/

namespace GermanLegalLean
namespace Authority

/-- Ereignisbeleg mit einer Zeitmarke bei feststehender Einordnung.
    Eine tatsächliche Zeitmarke und ein ausdrückliches Ausbleiben widersprechen einander. -/
structure Event where
  occurredAt : Option Tick := none
  occurred : Evidence := .unknown
  deriving Repr, Inhabited

def Event.absent : Event := { occurred := .no }

def Event.known (tick : Tick) : Event := { occurredAt := some tick, occurred := .yes }

/-- Abgabe und die übrigen Wirksamkeitsvoraussetzungen werden vorgegeben.
    Die Vertretungsbefugnis bleibt eine eigene Fallprämisse. -/
structure RepresentativeEvent where
  declaration : Event := {}
  issuer : String := ""
  authorized : Evidence := .unknown
  deriving Repr, Inhabited

def RepresentativeEvent.absent : RepresentativeEvent := { declaration := Event.absent }

def RepresentativeEvent.known (tick : Tick) (issuer : String) : RepresentativeEvent :=
  { declaration := Event.known tick, issuer, authorized := .yes }

/-- Der rechtlich festgestellte Wirkungsbeginn und das Entscheidungsdatum
    werden getrennt erfasst. -/
structure CourtDecision where
  decision : Event := {}
  effectiveFrom : Option Tick := none
  deriving Repr, Inhabited

def CourtDecision.absent : CourtDecision := { decision := Event.absent }

def CourtDecision.known (decisionAt effectiveAt : Tick) : CourtDecision :=
  { decision := Event.known decisionAt, effectiveFrom := some effectiveAt }

structure Enterprise where
  id : String := "E112"
  grant : RepresentativeEvent := {}
  minorAtGrant : Evidence := .unknown
  grantApproval : CourtDecision := {}
  inBusinessScope : Evidence := .unknown
  withdrawal : RepresentativeEvent := {}
  withdrawalApproval : CourtDecision := {}
  deriving Repr, Inhabited

inductive EmploymentMatter where
  | unspecified
  | entry
  | termination
  | fulfillment
  | unrelated
  deriving Repr, Inhabited, DecidableEq

structure Employment where
  id : String := "E113"
  grant : RepresentativeEvent := {}
  minorAtGrant : Evidence := .unknown
  matter : EmploymentMatter := .unspecified
  directlyCovers : Evidence := .unknown
  singleGrant : Evidence := .unknown
  sameKind : Evidence := .unknown
  inDoubt : Evidence := .unknown
  withdrawal : RepresentativeEvent := {}
  restriction : RepresentativeEvent := {}
  restrictionCovers : Evidence := .unknown
  guardianRefusal : Event := {}
  guardianAuthorized : Evidence := .unknown
  minorApplication : Event := {}
  wardInterest : Evidence := .unknown
  substitution : CourtDecision := {}
  minorAtSubstitution : Evidence := .unknown
  deriving Repr, Inhabited

end Authority

/-- Je Rechtsgrund sind Ereignisse, Zeitpunkt und Reichweite der ausgewählten
    Ermächtigung anzugeben. -/
structure AuthorityFacts where
  enterprise : Authority.Enterprise := {}
  employment : Authority.Employment := {}
  transactionNeedsCourt : Evidence := .unknown
  deriving Repr, Inhabited

/-- Vollständigkeitsprämisse für synthetische Fälle ohne Ermächtigungen. -/
def AuthorityFacts.none : AuthorityFacts :=
  { enterprise := {
      grant := Authority.RepresentativeEvent.absent
      grantApproval := Authority.CourtDecision.absent
      withdrawal := Authority.RepresentativeEvent.absent
      withdrawalApproval := Authority.CourtDecision.absent }
    employment := {
      grant := Authority.RepresentativeEvent.absent
      withdrawal := Authority.RepresentativeEvent.absent
      restriction := Authority.RepresentativeEvent.absent
      guardianRefusal := Authority.Event.absent
      minorApplication := Authority.Event.absent
      substitution := Authority.CourtDecision.absent } }

structure AuthorityAnalysis where
  rules : List Rule
  enterpriseCovers : Guard
  employmentCovers : Guard

namespace Authority

private def enterpriseGrantSource := "bgb.112.1.1.enterprise-authority"
private def enterpriseScopeSource := "bgb.112.1.1.enterprise-scope"
private def enterpriseExceptionSource := "bgb.112.1.2.court-exception"
private def enterpriseWithdrawalSource := "bgb.112.2.1.withdrawal-approval"
private def employmentGrantSource := "bgb.113.1.1.employment-authority"
private def employmentScopeSource := "bgb.113.1.1.employment-scope"
private def employmentExceptionSource := "bgb.113.1.2.court-contract-exception"
private def employmentChangeSource := "bgb.113.2.1.withdrawal-or-restriction"
private def courtPowerSource := "bgb.113.3.1.judicial-substitution"
private def courtDutySource := "bgb.113.3.2.judicial-duty"
private def presumptionSource := "bgb.113.4.1.presumption"

private def representationSources :=
  ["bgb.1629.1.1.parental-representation", "bgb.1789.2.1.guardian-representation"]

private def permissionSources :=
  ["bgb.1643.1.1.parental-court-approval", "bgb.1799.1.1.guardian-court-approval"]

private def ageSources := ["bgb.2.1.adult", "bgb.106.1.limited"]

private def timing (label : String) (eventAt : Option Tick) (horizon : Tick) : Guard :=
  match eventAt with
  | some t => Guard.check (s!"{label} bei {t} bis Zeitmarke {horizon}") (t ≤ horizon)
  | none => Guard.fact (s!"{label}: Zeitmarke fehlt") .unknown

private def Event.holdsBy (f : Event) (label : String) (sources : List String)
    (horizon : Tick) : Guard :=
  let evidence :=
    if f.occurred == .no && f.occurredAt.isSome then .disputed else f.occurred
  Guard.all [Guard.fact label evidence sources, timing label f.occurredAt horizon]

private def RepresentativeEvent.holdsBy (f : RepresentativeEvent) (label source : String)
    (horizon : Tick) : Guard :=
  Guard.all [
    f.declaration.holdsBy (s!"{label}: Erklärung im Übrigen wirksam")
      [source, "bgb.130.1.1.absence-and-receipt", "bgb.131.2.1.recipient-limited"] horizon,
    Guard.fact
      (if f.issuer.isEmpty then s!"Vertretungsbefugnis bei {label}"
       else s!"Vertretungsbefugnis von {f.issuer} bei {label}")
      f.authorized (source :: representationSources)]

private def CourtDecision.holdsBy (f : CourtDecision) (label source : String)
    (observedAt effectAt : Tick) : Guard :=
  let decision :=
    if f.decision.occurred == .no && f.effectiveFrom.isSome then
      { f.decision with occurred := .disputed }
    else f.decision
  Guard.all [
    decision.holdsBy (s!"{label}: wirksame familiengerichtliche Entscheidung") [source]
      observedAt,
    timing (s!"{label}: rechtlich bestimmter Wirkungsbeginn") f.effectiveFrom effectAt]

private def beforeEvent (label : String) (eventAt : Option Tick)
    (earlier : Tick → Guard) : Guard :=
  match eventAt with
  | some 0 => Guard.bottom
  | some (t + 1) => earlier t
  | none => Guard.fact (s!"{label}: Zeitmarke des Änderungsereignisses fehlt") .unknown

private def enterpriseGrant (f : Enterprise) (observedAt effectAt : Tick) : Guard :=
  Guard.all [
    f.grant.holdsBy "Erteilung der Erwerbsermächtigung" enterpriseGrantSource effectAt,
    Guard.fact "Minderjährigkeit bei Erteilung der Erwerbsermächtigung"
      f.minorAtGrant ageSources,
    f.grantApproval.holdsBy "Genehmigung der Erwerbsermächtigung" enterpriseGrantSource
      observedAt effectAt]

private def enterpriseWithdrawal (f : Enterprise) (observedAt effectAt : Tick) : Guard :=
  Guard.all [
    f.withdrawal.holdsBy "Rücknahme der Erwerbsermächtigung" enterpriseWithdrawalSource effectAt,
    beforeEvent "Rücknahme der Erwerbsermächtigung" f.withdrawal.declaration.occurredAt
      (enterpriseGrant f observedAt),
    f.withdrawalApproval.holdsBy "Genehmigung der Rücknahme" enterpriseWithdrawalSource
      observedAt effectAt]

private def latest (first second : Option Tick) : Option Tick := do
  let a ← first
  let b ← second
  return max a b

private def employmentGrant (f : Employment) (horizon : Tick) : Guard :=
  Guard.all [
    f.grant.holdsBy "Erteilung der Arbeitsermächtigung" employmentGrantSource horizon,
    Guard.fact "Minderjährigkeit bei Erteilung der Arbeitsermächtigung"
      f.minorAtGrant ageSources]

private def substitutionPower (f : Employment) (horizon : Tick) : Guard :=
  Guard.all [
    f.guardianRefusal.holdsBy "Verweigerung der Arbeitsermächtigung durch den Vormund"
      [courtPowerSource] horizon,
    Guard.fact "Vormund ist der gesetzliche Vertreter bei der Verweigerung" f.guardianAuthorized
      (courtPowerSource :: representationSources),
    f.minorApplication.holdsBy "Antrag des Minderjährigen auf gerichtliche Ersetzung"
      [courtPowerSource] horizon]

private def courtGrant (f : Employment) (observedAt effectAt : Tick) : Guard :=
  Guard.all [
    f.substitution.holdsBy "Gerichtliche Ersetzung der Arbeitsermächtigung"
      courtPowerSource observedAt effectAt,
    beforeEvent "Gerichtliche Ersetzung der Arbeitsermächtigung" f.substitution.decision.occurredAt
      (substitutionPower f),
    Guard.fact "Minderjährigkeit bei gerichtlicher Ersetzung" f.minorAtSubstitution ageSources]

private def employmentGrantFromEither (f : Employment) (observedAt effectAt : Tick) : Guard :=
  Guard.any [employmentGrant f effectAt, courtGrant f observedAt effectAt]

private def employmentChange (f : Employment) (event : RepresentativeEvent) (label : String)
    (observedAt effectAt : Tick) : Guard :=
  Guard.all [
    event.holdsBy label employmentChangeSource effectAt,
    beforeEvent label event.declaration.occurredAt (employmentGrantFromEither f observedAt)]

private def employmentScope (f : Employment) : Guard :=
  match f.matter with
  | .entry => Guard.fact "Eingehen eines bereits erfassten Dienst- oder Arbeitsverhältnisses"
      f.directlyCovers [employmentScopeSource]
  | .termination => Guard.fact "Aufhebung eines Dienst- oder Arbeitsverhältnisses der gestatteten Art"
      f.directlyCovers [employmentScopeSource]
  | .fulfillment => Guard.fact "Erfüllung einer Verpflichtung aus einem gestatteten Verhältnis"
      f.directlyCovers [employmentScopeSource]
  | .unrelated => Guard.bottom
  | .unspecified => Guard.fact "Zuordnung zum Dienst- oder Arbeitsverhältnis nicht geklärt"
      .unknown [employmentScopeSource]

private def presumedScope (f : Employment) : Guard :=
  Guard.all [
    match f.matter with
    | .entry => Guard.top
    | .unspecified => Guard.fact "Eingehung eines weiteren Dienst- oder Arbeitsverhältnisses"
        .unknown [presumptionSource]
    | _ => Guard.bottom,
    Guard.fact "Die Ermächtigung ist für einen einzelnen Fall erteilt"
      f.singleGrant [presumptionSource],
    Guard.fact "Das weitere Dienst- oder Arbeitsverhältnis ist von derselben Art"
      f.sameKind [presumptionSource],
    Guard.fact "Nach Auslegung bleibt der allgemeine Umfang der Einzelermächtigung zweifelhaft"
      f.inDoubt [presumptionSource]]

/-- Maßgeblich für die Reichweite ist der Zeitpunkt der Erklärung.
    Später wirksame Änderungen erscheinen in der Bewertung als Ereignisse. -/
def analyze (f : AuthorityFacts) (s : Situation) (limited : Guard) : AuthorityAnalysis :=
  let enterprise := f.enterprise
  let employment := f.employment
  let atDeclaration := s.declarationAt
  let horizon := s.asOf
  let enterpriseObject := Subject.authorization enterprise.id
  let employmentObject := Subject.authorization employment.id
  let courtNeed := Guard.fact "Konkretes Rechtsgeschäft bedarf bei Vornahme durch den Vertreter der Familiengerichtsgenehmigung"
    f.transactionNeedsCourt permissionSources
  let legalTransaction := Guard.check "Konkretes Rechtsgeschäft bestimmt" (s.kind != .standalone)
  let enterpriseApplicable := Guard.all [
    limited,
    legalTransaction,
    enterpriseGrant enterprise horizon atDeclaration,
    Guard.deny (enterpriseWithdrawal enterprise horizon atDeclaration),
    Guard.fact "Das Rechtsgeschäft gehört zum selbständigen Erwerbsgeschäft"
      enterprise.inBusinessScope [enterpriseScopeSource]]
  let employmentWithdrawn :=
    employmentChange employment employment.withdrawal "Rücknahme der Arbeitsermächtigung"
      horizon atDeclaration
  let employmentRestricted :=
    employmentChange employment employment.restriction "Einschränkung der Arbeitsermächtigung"
      horizon atDeclaration
  let employmentRestrictionApplies := Guard.all [
    employmentRestricted,
    Guard.fact "Die Einschränkung erfasst das konkrete Rechtsgeschäft"
      employment.restrictionCovers [employmentChangeSource]]
  let employmentActive := Guard.all [
    limited,
    legalTransaction,
    employmentGrantFromEither employment horizon atDeclaration,
    Guard.deny employmentWithdrawn,
    Guard.deny employmentRestrictionApplies]
  let employmentPresumed := Guard.all [employmentActive, presumedScope employment]
  let employmentApplicable := Guard.all [
    employmentActive, Guard.any [employmentScope employment, presumedScope employment]]
  let employmentCourtNeed :=
    Guard.all [Guard.check "Rechtsgeschäft ist ein Vertrag" (s.kind == .contract), courtNeed]
  let enterpriseGrantFrom := latest enterprise.grant.declaration.occurredAt
    enterprise.grantApproval.effectiveFrom
  let enterpriseWithdrawalFrom := latest enterprise.withdrawal.declaration.occurredAt
    enterprise.withdrawalApproval.effectiveFrom
  { enterpriseCovers := Guard.all [enterpriseApplicable, Guard.deny courtNeed]
    employmentCovers := Guard.all [employmentApplicable, Guard.deny employmentCourtNeed]
    rules := [
      mkRule "112.grant" [enterpriseGrantSource] enterpriseObject .authorizationGranted
        (enterpriseGrant enterprise horizon horizon) enterpriseGrantFrom
        enterprise.grant.declaration.occurredAt,
      mkRule "112.court-exception" [enterpriseScopeSource, enterpriseExceptionSource]
        s.actSubject .authorizationCourtException (Guard.all [enterpriseApplicable, courtNeed]),
      mkRule "112.withdrawal" [enterpriseWithdrawalSource] enterpriseObject .authorizationChanged
        (enterpriseWithdrawal enterprise horizon horizon) enterpriseWithdrawalFrom
        enterprise.withdrawal.declaration.occurredAt,
      mkRule "113.grant" [employmentGrantSource] employmentObject .authorizationGranted
        (employmentGrant employment horizon) employment.grant.declaration.occurredAt
        employment.grant.declaration.occurredAt,
      mkRule "113.court-exception" [employmentScopeSource, employmentExceptionSource]
        s.actSubject .authorizationCourtException
        (Guard.all [employmentApplicable, employmentCourtNeed]),
      mkRule "113.withdrawal" [employmentChangeSource] employmentObject .authorizationChanged
        (employmentChange employment employment.withdrawal "Rücknahme der Arbeitsermächtigung"
          horizon horizon) employment.withdrawal.declaration.occurredAt employment.withdrawal.declaration.occurredAt,
      mkRule "113.restriction" [employmentChangeSource] employmentObject .authorizationChanged
        (employmentChange employment employment.restriction "Einschränkung der Arbeitsermächtigung"
          horizon horizon) employment.restriction.declaration.occurredAt employment.restriction.declaration.occurredAt,
      mkRule "113.can-substitute" [courtPowerSource] employmentObject .judicialSubstitutionPermitted
        (substitutionPower employment horizon),
      mkRule "113.must-substitute" [courtPowerSource, courtDutySource] employmentObject .judicialDuty
        (Guard.all [
          substitutionPower employment horizon,
          Guard.fact "Ermächtigung liegt im Interesse des Mündels" employment.wardInterest
            [courtDutySource]]),
      mkRule "113.court-grant" [courtPowerSource] employmentObject .judicialSubstitution
        (courtGrant employment horizon horizon) employment.substitution.effectiveFrom
        employment.substitution.decision.occurredAt,
      mkRule "113.presumption" [presumptionSource] s.actSubject .authorizationPresumed
        employmentPresumed (some atDeclaration)] }

end Authority

def AuthorityFacts.analyze := Authority.analyze

end GermanLegalLean
