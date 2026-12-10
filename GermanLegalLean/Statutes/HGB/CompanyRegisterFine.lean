import GermanLegalLean.Statutes.HGB.CompanyRegister

namespace GermanLegalLean.HGB.CompanyRegisterFine

open BGB.AvoidanceGrounds (Observation)

abbrev offenceSource := "hgb.104a.1.1.culpable-transmission-violation"
abbrev fineSource := "hgb.104a.1.2.statutory-maximum-fine"
abbrev authoritySource := "hgb.104a.2.1.bafin-competent-administrative-authority"

inductive Fault where
  | intentional | reckless | ordinaryNegligence | none | unresolved | disputed
  deriving Repr

def Fault.qualifies : Fault → Guard
  | .intentional | .reckless => .top
  | .ordinaryNegligence | .none => .bottom
  | .unresolved => .fact "Vorsatz oder Leichtfertigkeit ist ungeklärt" .unknown [offenceSource]
  | .disputed => .fact "Vorsatz oder Leichtfertigkeit ist streitig" .disputed [offenceSource]

structure Review where
  filing : CompanyRegister.Filing
  person : String
  personallyResponsible : Evidence
  dutyDue : Observation
  transmission : CompanyRegister.TransmissionStatus
  fault : Fault
  unlawfulAndBlameworthy : Evidence
  canBePursued : Evidence
  deriving Repr

def Review.transmissionViolation (r : Review) : Guard := .all [
  r.filing.responsibleFilerDuty,
  r.dutyDue.seen r.filing.datum.assessment.asOf
    "Die konkrete Übermittlungspflicht war zum maßgeblichen Prüfzeitpunkt zu erfüllen" [offenceSource],
  .fact "Die erforderlichen Daten fehlen oder wurden unrichtig oder unvollständig übermittelt"
    (match r.transmission with
     | .omitted | .inaccurate | .incomplete => .yes
     | .proper | .wrongManner => .no
     | .unknown => .unknown
     | .disputed => .disputed) [offenceSource]]

def Review.offence (r : Review) : Guard := .all [
  r.transmissionViolation,
  .check "Die möglicherweise verantwortliche Person ist bestimmt" (!r.person.isEmpty),
  .fact "Die Übermittlungspflicht und die Zuwiderhandlung sind der geprüften Person zuzurechnen"
    r.personallyResponsible [offenceSource],
  r.fault.qualifies,
  .fact "Der Verstoß ist rechtswidrig und der handelnden Person vorwerfbar"
    r.unlawfulAndBlameworthy [offenceSource]]

def statutoryMaximumCents : Nat := 20_000_000

def Fault.ordinaryMaximumCents : Fault → Option Nat
  | .intentional => some statutoryMaximumCents
  | .reckless => some (statutoryMaximumCents / 2)
  | _ => Option.none

def Review.canFine (r : Review) : Guard := .all [
  r.offence,
  .fact "Der festgestellte Verstoß kann geahndet werden" r.canBePursued [fineSource]]

def Review.withinOrdinaryFineRange (r : Review) (amountCents : Nat) : Guard := .all [
  r.canFine,
  match r.fault.ordinaryMaximumCents with
  | some ceiling => .check "Die Geldbuße liegt im regulären Rahmen nach § 104a HGB und § 17 Abs. 1 und 2 OWiG"
      (500 ≤ amountCents && amountCents ≤ ceiling)
  | none => .fact "Der für die Handlungsform geltende Bußgeldrahmen steht nicht fest" .unknown [fineSource]]

def Review.regularCeilingMayBeExceeded (r : Review) (benefitCents : Option Nat) : Guard := .all [
  r.canFine,
  match r.fault.ordinaryMaximumCents, benefitCents with
  | some ceiling, some benefit => .check
      "Der nachgewiesene wirtschaftliche Vorteil kann im regulären Bußgeldrahmen nicht überstiegen werden"
      (ceiling ≤ benefit)
  | _, _ => .fact "Bußgeldrahmen oder wirtschaftlicher Vorteil des Betroffenen ist ungeklärt" .unknown [fineSource]]

inductive AdministrativeAuthority where
  | bafin | federalOfficeOfJustice | stateAuthority | other | unresolved
  deriving Repr

structure Proceeding where
  assessment : CompanyRegister.Assessment
  concernsSection104a : Evidence
  authority : AdministrativeAuthority
  deriving Repr

def Proceeding.competent (p : Proceeding) : Guard := .all [
  p.assessment.scope authoritySource,
  .fact "Das Verwaltungsverfahren betrifft den Vorwurf einer Ordnungswidrigkeit nach § 104a HGB"
    p.concernsSection104a [authoritySource],
  match p.authority with
  | .bafin => .top
  | .federalOfficeOfJustice | .stateAuthority | .other => .bottom
  | .unresolved => .fact "Die befasste Verwaltungsbehörde ist ungeklärt" .unknown [authoritySource]]

end GermanLegalLean.HGB.CompanyRegisterFine
